module
public import Resonant.Coast.Calculus

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

variable {A : ℕ → Field N} {F : ℕ → E N → E N}

lemma All.inv_denom (h : All X x A q) (hp : 0 < denom q x) :
    All X x (fun i z => (denom (A i) z)⁻¹) (fun z => (denom q z)⁻¹) :=
  ((h.derivative.apply h.grad).add (h.mul h)).inv hp.ne'

lemma All.tang (h : All X x A q) (hp : 0 < denom q x) (v : E N) :
    All X x (fun i => Coast.tang (A i) v) (Coast.tang q v) :=
  (All.constant X x v).sub (((h.derivative.apply (All.constant X x v)).mul
    (h.inv_denom hp)).smul h.grad)

lemma All.adjust (h : All X x A q) (hp : 0 < denom q x) (g : All X x F Φ) :
    All X x (fun i => Coast.adjust (A i) (F i)) (Coast.adjust q Φ) :=
  g.add (h.smul ((h.inv_denom hp).smul
    ((h.grad.derivative.apply g).sub (g.derivative.apply h.grad))))

lemma All.inside (h : All X x A q) (v : E N) :
    All X x (fun i => Coast.inside (A i) v) (Coast.inside q v) :=
  (h.mul h).smul (All.constant X x v)

structure System (M : Motion atTop B d P Q) (F : ℕ → E N → E N) (Φ : E N → E N) : Prop where
  good : ∀ i, Preserves (B i) (F i)
  converges : ∀ {σ : ℕ → ℕ}, Tendsto σ atTop atTop → ∀ {X : ℕ → E N} {x},
    (∀ i, X i ∈ d.closed) → x ∈ d.closed → Tendsto X atTop (𝓝 x) →
      All (fun i => P (σ i) (X i)) x (F ∘ σ) Φ

lemma tang_system (M : Motion atTop B d P Q) (H : Defining d q) (v : E N) :
    System M (fun i => adjust (q ∘ Q i) (tang (q ∘ Q i) v)) (adjust q (tang q v)) := by
  refine ⟨fun i => preserve_tang (M.valid i) (pull_defining (M.coord i) M.limit (M.valid i) H) v,?_⟩
  intro σ hσ X x hx hx' ht
  have h : All (fun i => P (σ i) (X i)) x (fun i => q ∘ Q (σ i)) q :=
    pulled (M.reindex hσ) H.smooth hx hx' ht
  exact h.adjust (H.pos M.limit hx') (h.tang (H.pos M.limit hx') v)

lemma inside_system (M : Motion atTop B d P Q) (H : Defining d q) (v : E N) :
    System M (fun i => inside (q ∘ Q i) v) (inside q v) := by
  refine ⟨fun i => preserve_inside (pull_defining (M.coord i) M.limit (M.valid i) H) v,?_⟩
  intro σ hσ X x hx hx' ht
  have h : All (fun i => P (σ i) (X i)) x (fun i => q ∘ Q (σ i)) q :=
    pulled (M.reindex hσ) H.smooth hx hx' ht
  exact h.inside v

def component (F : ℕ → E N → E N) (j : Fin N) := fun i x => F i x j

lemma System.component_smooth {M : Motion atTop B d P Q} (H : System M F Φ) (i : ℕ) (j : Fin N) :
    Smooth (B i).closed (component F j i) :=
  fun z hz => (EuclideanSpace.proj j : E N →L[ℝ] ℝ).contDiff.contDiffAt.comp z
    ((H.good i).smooth _ hz)

lemma System.bounds {M : Motion atTop B d P Q} (H : System M F Φ) (j : Fin N) (k : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ z ∈ (B i).closed,
      ‖iteratedFDeriv ℝ k (component F j i) z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := bounded M.limit.compact
    (F := fun i z => ‖iteratedFDeriv ℝ k (component F j i) (P i z)‖) (by
      intro σ hσ X x hx hx' ht
      have h := (H.converges hσ hx hx' ht k).map (EuclideanSpace.proj j : E N →L[ℝ] ℝ).contDiff
      exact ⟨_,(h.atOrder k le_rfl).norm⟩)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi y hy
  have he := (M.coord i).backward _ hy
  simpa only [he.2.2] using hi _ he.2.1

end Corner.Coast
