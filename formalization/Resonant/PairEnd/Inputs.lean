module
public import Resonant.PairRegime.Criterion

@[expose] public noncomputable section
namespace Corner.PairEnd
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B 4} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B 4} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin 4 → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
variable {B₃ B₄ c₀ : ℝ} {D₃ : PairAxes.Two} {D₄ : ι → PairAxes.Two}
    {V₀ : ι → E 4 → E 4} {e₃ : Fin 4 → Packet 1}
open SpatialJet
open PairJet
open MovingJet BlockSpeed
open PairRegime

lemma numbers (h : PairScale.Uniform R ν₀ Y₀ ψ n₁ m₁ β U P₃ B₁ B₂ c₀)
    (ha : 0 < ν₀.a) : Numbers R ν₀.a B₁ B₂ := by
  refine ⟨ha,h.first,h.second,gap_cost h.pos ?_,gap_cost h.pos ?_,gap_cost h.pos ?_⟩
  · filter_upwards [h.coeff,R.scale] with i hi hs
    exact (mul_le_of_le_one_right h.pos.le (pow_le_one₀ hs.1.le hs.2)).trans
      (hi.2.1.trans (le_abs_self _))
  · exact h.coeff.mono fun _ hi => hi.2.2.1
  · exact h.coeff.mono fun _ hi => hi.2.2.2

def ScaledAt (d H a B C : ℝ) :=
  ∀ z : Item, z.Valid → a ≤ z.a → z.a ≤ 3*a → z.B = B → z.C = C →
    z.ε = H ^ d → H ^ (-d) < z.r → z.result

lemma apply_slice {V : E 4 → ℝ} {Q : E 4 → E 4}
    (hs : ScaledAt d H a B₃ B₄) (hb : a ≤ b) (hb' : b ≤ 3*a)
    (hB : 0 < B₃) (hp : B₃+B₄ ≠ 0) (hm : B₃-B₄ ≠ 0)
    (hv : 0 < a) (hr : 0 < r) (hh : H^(-d) < r/Real.sqrt |t|)
    (h : MovingJet.Slice V Q (PairCubic.field D₃ B₃ B₄)
      (DilateField.sign b t * |t|) t r (H^d)) :
    EndCriteria.Reduced V Q true t r B₃ B₄ := by
  let s := Real.sqrt |t|
  have h₀ : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr h.nonzero)
  let z : Item := ⟨D₃,b,B₃,B₄,t,r/s,H^d,DilateField.pull s V,DilateField.actual s Q,
    DilateField.stretch s Q⟩
  have he : z.Valid := ⟨hv.trans_le hb,hB,hp,hm,h.nonzero,div_pos hr h₀,PairSlice.scaled h⟩
  exact PhaseLift.physical h₀ h.potential (hs z he hb hb' rfl rfl rfl hh)

end Corner.PairEnd
