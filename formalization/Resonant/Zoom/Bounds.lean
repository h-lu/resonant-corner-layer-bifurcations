module
public import Resonant.Zoom.Interior

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}



def Local (l : Filter ι) (A : ι → Field N) :=
  ∀ R : ℝ, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → ContDiffAt ℝ ∞ (A i) x

def Bdd (l : Filter ι) (A : ι → Field N) :=
  ∀ R : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → |A i x| ≤ C

def Agree (l : Filter ι) (A B : ι → Field N) :=
  ∀ R : ℝ, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → A i x = B i x

def diff (A : ι → Field N) (v : E N) := fun i => D (A i) v

def FiniteBounds (l : Filter ι) (A : ι → Field N) : ℕ → Prop
  | 0 => Bdd l A
  | n+1 => Bdd l A ∧ ∀ v : E N, FiniteBounds l (diff A v) n

def BoundedJets (l : Filter ι) (A : ι → Field N) := Local l A ∧ ∀ n, FiniteBounds l A n

lemma D_inf (ha : ContDiffAt ℝ ∞ f x) (v : E N) : ContDiffAt ℝ ∞ (D f v) x :=
  (ha.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const

lemma Local.diff (h : Local l A) (v : E N) : Local l (diff A v) :=
  fun R => (h R).mono fun _ hi _ hx => D_inf (hi _ hx) v

lemma Local.add (h : Local l A) (k : Local l B) : Local l (A+B) :=
  fun R => ((h R).and (k R)).mono fun _ hi _ hx => (hi.1 _ hx).add (hi.2 _ hx)

lemma Local.sub (h : Local l A) (k : Local l B) : Local l (A-B) :=
  fun R => ((h R).and (k R)).mono fun _ hi _ hx => (hi.1 _ hx).sub (hi.2 _ hx)

lemma Local.mul (h : Local l A) (k : Local l B) : Local l (A*B) :=
  fun R => ((h R).and (k R)).mono fun _ hi _ hx => (hi.1 _ hx).mul (hi.2 _ hx)

lemma Agree.germ (h : Agree l A B) (R : ℝ) :
    ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → A i =ᶠ[𝓝 x] B i := by
  filter_upwards [h (R+1)] with i hi x hx
  filter_upwards [continuous_norm.continuousAt.eventually
      (Iio_mem_nhds (show ‖x‖ < R+1 by linarith))] with y hy
  exact hi y (le_of_lt hy)

lemma Agree.diff (h : Agree l A B) (v : E N) : Agree l (diff A v) (diff B v) :=
  fun R => (h.germ R).mono fun _ hi _ hx => by
    simp only [Zoom.diff,D,(hi _ hx).fderiv_eq]

lemma Local.congr (h : Local l A) (he : Agree l A B) : Local l B :=
  fun R => ((h R).and (he.germ R)).mono fun _ hi _ hx =>
    (hi.1 _ hx).congr_of_eventuallyEq (hi.2 _ hx).symm

lemma Bdd.congr (h : Bdd l A) (he : Agree l A B) : Bdd l B := by
  intro R
  obtain ⟨C,hc,hC⟩ := h R
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,he R] with i hi he x hx
  rw [← he x hx]; exact hi x hx

lemma Bdd.add (h : Bdd l A) (k : Bdd l B) : Bdd l (A+B) := by
  intro R
  obtain ⟨C,hc,hC⟩ := h R
  obtain ⟨D,hd,hD⟩ := k R
  exact ⟨C+D,by positivity,(hC.and hD).mono fun _ e _ hx =>
    (abs_add_le ..).trans (add_le_add (e.1 _ hx) (e.2 _ hx))⟩

lemma Bdd.sub (h : Bdd l A) (k : Bdd l B) : Bdd l (A-B) := by
  intro R
  obtain ⟨C,hc,hC⟩ := h R
  obtain ⟨D,hd,hD⟩ := k R
  exact ⟨C+D,by positivity,(hC.and hD).mono fun _ e _ hx =>
    (abs_sub ..).trans (add_le_add (e.1 _ hx) (e.2 _ hx))⟩

lemma Bdd.mul (h : Bdd l A) (k : Bdd l B) : Bdd l (A*B) := by
  intro R
  obtain ⟨C,hc,hC⟩ := h R
  obtain ⟨D,hd,hD⟩ := k R
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hC,hD] with i hi he x hx
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hi _ hx) (he _ hx) (abs_nonneg _) hc.le

lemma FiniteBounds.base (h : FiniteBounds l A n) : Bdd l A := by
  cases n with
  | zero => exact h
  | succ => exact h.1

lemma FiniteBounds.congr (h : FiniteBounds l A n) (he : Agree l A B) : FiniteBounds l B n := by
  induction n generalizing A B with
  | zero => exact h.base.congr he
  | succ _ ih => exact ⟨h.base.congr he,fun v => ih (h.2 v) (he.diff v)⟩

lemma BoundedJets.bdd (h : BoundedJets l A) : Bdd l A := h.2 0
lemma BoundedJets.diff (h : BoundedJets l A) (v : E N) : BoundedJets l (diff A v) :=
  ⟨h.1.diff v,fun n => (h.2 (n+1)).2 v⟩

lemma BoundedJets.congr (h : BoundedJets l A) (he : Agree l A B) : BoundedJets l B :=
  ⟨h.1.congr he,fun n => (h.2 n).congr he⟩

end Corner.Zoom

