module
public import Resonant.RayEnergy.Read
public import Resonant.Cluster.Conclusion

@[expose] public noncomputable section
namespace Corner.JetEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}

structure Approx (R : Regime ι) (u v : ι → Y) : Prop where
  right : Cost R false v
  diff : Cost R true (fun i => u i - v i)

namespace Approx

lemma left (h : Approx R f₁ f₂) : Cost R false f₁ :=
  (h.diff.bounded.add h.right).congr (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma refl (h : Cost R false f₁) : Approx R f₁ f₁ :=
  ⟨h,(Cost.zero R true).congr (Eventually.of_forall fun _ => sub_self _)⟩

lemma zero (h : Cost R true f₁) : Approx R f₁ (fun _ => 0) :=
  ⟨Cost.zero R false,h.congr (Eventually.of_forall fun _ => sub_zero _)⟩

lemma flat (h : Approx R f₁ (fun _ => 0)) : Cost R true f₁ :=
  h.diff.congr (Eventually.of_forall fun _ => (sub_zero _).symm)

lemma symm (h : Approx R f₁ f₂) : Approx R f₂ f₁ :=
  ⟨h.left,((Cost.zero R true).sub h.diff).congr (Eventually.of_forall fun _ => by dsimp only; abel)⟩

lemma trans (h : Approx R f₁ f₂) (k : Approx R f₂ f₃) : Approx R f₁ f₃ :=
  ⟨k.right,(h.diff.add k.diff).congr (Eventually.of_forall fun _ => by dsimp only; abel)⟩

lemma congr (h : Approx R f₁ f₂) (he : f₃ =ᶠ[R.l] f₁) (hg : f₄ =ᶠ[R.l] f₂) : Approx R f₃ f₄ :=
  ⟨h.right.congr hg,h.diff.congr (he.sub hg)⟩

lemma add (h : Approx R f₁ f₂) (k : Approx R f₃ f₄) :
    Approx R (fun i => f₁ i + f₃ i) (fun i => f₂ i + f₄ i) :=
  ⟨h.right.add k.right,(h.diff.add k.diff).congr (Eventually.of_forall fun _ => by dsimp only; abel)⟩

lemma sub (h : Approx R f₁ f₂) (k : Approx R f₃ f₄) :
    Approx R (fun i => f₁ i - f₃ i) (fun i => f₂ i - f₄ i) :=
  ⟨h.right.sub k.right,(h.diff.sub k.diff).congr (Eventually.of_forall fun _ => by dsimp only; abel)⟩

lemma smul [NormedSpace ℝ Y] (h : Approx R f₁ f₂) (a : ℝ) :
    Approx R (fun i => a • f₁ i) (fun i => a • f₂ i) :=
  ⟨h.right.smul (Cost.const R a),(h.diff.smul (Cost.const R a)).congr
    (Eventually.of_forall fun _ => (smul_sub _ _ _).symm)⟩

lemma op [NormedSpace ℝ Y] [NormedSpace ℝ Y'] (h : Approx R f₁ f₂)
    {L : ι → Y →L[ℝ] Y'} (hl : Cost R false L) :
    Approx R (fun i => L i (f₁ i)) (fun i => L i (f₂ i)) :=
  ⟨apply_right hl h.right,(apply_right hl h.diff).congr
    (Eventually.of_forall fun _ => (map_sub _ _ _).symm)⟩

lemma mul {E : Type} [NormedRing E] {f g p q : ι → E} (h : Approx R f g) (k : Approx R p q) :
    Approx R (fun i => f i * p i) (fun i => g i * q i) :=
  ⟨h.right.mul k.right,((h.diff.mul k.left).add (k.diff.mul_left h.right)).congr
    (Eventually.of_forall fun _ => by dsimp only; rw [sub_mul,mul_sub]; abel)⟩

lemma square {E : Type} [NormedRing E] {f g : ι → E} (h : Approx R f g) :
    Approx R (fun i => f i ^ 2) (fun i => g i ^ 2) := by
  simpa only [sq] using h.mul h

end Approx

end Corner.JetEnergy
