module
import Resonant.Locality.Interior
public import Resonant.Fast.Tangent

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}

def profile (B : Base N) (p : Pulses N) (i : ℕ) := restrict B (p.e i)
def source (p : Pulses N) (i : ℕ) := PulsePrep.fast (p.H i) (p.e i)
def drive (B : Base N) (p : Pulses N) (i : ℕ) := restrict B (source p i)
def potential (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  Drift.potential B (p.dataAt B.d r) (adjusted p B.d A₀ i r) (p.H i) 0

lemma classical (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) :
    ∀ᶠ i in atTop, ClassicalField B.d (p.e i) := by
  obtain ⟨A,he,_⟩ := q.trials
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨_,hw⟩ := hs.wave hv B.ok hl hu
  filter_upwards [hw.reg.int] with i hi
  rw [he]
  exact PulsePrep.first_classical B.ok hl A (q.tests.1 _ (by simp)).1 _ hi

lemma realized (he : ClassicalField B.d (p.e i)) :
    Realizes B (p.e i) (profile B p i) ∧ Realizes B (source p i) (drive B p i) :=
  ⟨restrict_real (Counting.cont he),restrict_real (continuousOn_const.mul (Physical.lap_cont he.1))⟩

lemma profile_size (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) :
    ∃ C > 0, ∀ i, ‖emb B (profile B p i)‖ ≤ C := by
  obtain ⟨A,he,_⟩ := q.trials
  obtain ⟨l,_,hm⟩ := q.built.2.1.2.1
  have hc := q.tests.1 p.χ₁ (by simp)
  obtain ⟨a,ha⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  have hr := Annulus.scaled_cut B.ok hl A.outerCut A.tube
  have hz : ContDiff ℝ ∞ (A.gate * A.factor) := A.inner.reg.mul hr.2
  obtain ⟨b,hb⟩ := B.ok.compact.exists_bound_of_continuousOn hz.continuous.continuousOn
  refine ⟨|b| * |a| + 1,by positivity,fun i => ?_⟩
  let m := A.gate * A.factor * Annulus.rescale p.χ₁ A.phase (p.H i)
  have hs : ContinuousOn m B.d.closed := (hz.mul
    (Annulus.rescale_reg hc.1 hr.1 _)).continuous.continuousOn
  have hp := PulsePrep.continuity q i
  have hi : profile B p i = restrict B m * restrict B (p.Ψ i) := by
    have hf : p.e i = m * p.Ψ i := by
      rw [he,Annulus.Frame.first]
      unfold m
      ring
    ext x
    rw [profile,hf,ContinuousMap.mul_apply,← restrict_real (B := B) (hs.mul hp) x,
      ← restrict_real (B := B) hs x,← restrict_real (B := B) hp x]
    rfl
  have hv := restrict_real (B := B) hp
  have hn := pair_one ((pair_rep hv hv).trans (hm i).1.2.1)
  rw [hi]
  refine (emb_mul ..).trans ?_
  rw [hn,mul_one]
  refine sup (restrict_real (B := B) hs) (by positivity) fun x hx => ?_
  simp only [m,Pi.mul_apply,Annulus.rescale]
  rw [abs_mul]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg b)).trans (le_add_of_nonneg_right one_pos.le)
  · simpa [Real.norm_eq_abs] using (hb x hx).trans (le_abs_self b)
  simpa using (ha (A.phase x / p.H i)).trans (le_abs_self a)



lemma supported (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀) :
    ∃ c > 0, ∀ i, ∀ x ∈ d.closed, x ∉ Locality.strip d D (c*p.H i) → p.e i x = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := q.built.2.1.1
  have hc := ha.trans hb
  refine ⟨b,hc,fun i x hx ho => (he i).2.2.2.2.2.1 ⟨hx,fun h => ho ?_⟩⟩
  obtain ⟨y,hy,t,ht,rfl⟩ := h
  have hh := q.built.1.1 i
  exact ⟨y,hy,t,⟨(show -(b*p.H i) ≤ a*p.H i by
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)).trans ht.1,ht.2⟩,rfl⟩

lemma central (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀) :
    ∀ᶠ i in atTop, ∀ x ∈ d.closed, x ∉ Locality.coreTube d D (p.H i) → p.e i x = 0 := by
  obtain ⟨c,hc,hs⟩ := supported q
  have ht : Tendsto (fun i => c*Real.sqrt (p.H i)) atTop (𝓝 0) := by
    simpa using q.built.1.2.2.sqrt.const_mul c
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi x hx hk
  have hh := q.built.1.1 i
  have he : c*p.H i ≤ Real.sqrt (p.H i) := by
    simpa only [mul_assoc,← sq,Real.sq_sqrt hh.le,one_mul] using
      mul_le_mul_of_nonneg_right hi.le (Real.sqrt_nonneg (p.H i))
  refine hs i x hx (fun h => hk ?_)
  obtain ⟨y,hy,t,ht,rfl⟩ := h
  exact ⟨y,hy,t,abs_le.mp ((abs_le.mpr ht).trans he),rfl⟩


end Corner.Fast
