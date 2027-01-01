module
public import Resonant.PairSlice.Data

@[expose] public noncomputable section
namespace Corner.PairSlice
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

lemma accuracy (hp : 0 < H) (hh : H ≤ 1/16) (ht : Ends H P t)
    {u : ℝ} :
    (1/4)*H^d*|t| + H^(d+1)*|t| + (4*H^(P+(d+1)) + 1*H^d*u^2) ≤ H^d*(|t|+u^2) := by
  have he := (EvenSlope.relative hp (show H ≤ 1/8 by linarith) ht d).1
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ H^d * |t| by positivity)
  rw [Real.rpow_add_one hp.ne'] at he ⊢
  linarith [show 0 ≤ H^d * |t| by positivity]

theorem slices (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (h : PairJet.Flat R A₁ (PairJet.field D₄ B₁ B₂)) (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, Ends (R.h i) p t →
      ∃ b : ℝ, ν₀.a ≤ b ∧ b ≤ 3*ν₀.a ∧
        MovingJet.Slice (EndCriteria.energy B U β (R.h i) t (A₁ i).chart) ((A₁ i).chart.G t)
          (PairJet.field D₄ B₁ B₂ i) (DilateField.sign b t * |t|) t (R.h i ^ T) (R.h i ^ d) := by
  filter_upwards [PairJet.small D h d one_pos,mixed_bound D d,eventually_ge_atTop L]
    with T hT hM hL
  filter_upwards [EvenSlope.speed D G hc (show 0 < d+1 by positivity),eventually_ge_atTop P]
    with p he hp
  filter_upwards [hT (p+(d+1)),hM _ (show (0:ℝ) < 1/4 by norm_num),he,
    R.scale,SpatialJet.chart D,R.zero.eventually (Iic_mem_nhds (show (0:ℝ) < 1/16 by positivity)),
    origin D d hp,potential D] with i hq hm hs hi hu hb ho hv t ht
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := hs t ht
  have hu₁ := Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hL
  have hu₂ := ht.1.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hp)
  refine ⟨b,hb₁,hb₂,ht.nonzero hi.1,(hv t hu₂).mono hu₁,ho t ht,fun x hx => ?_⟩
  have hj : SpatialJet.Smooth (A₁ i).chart.G (R.h i ^ T) (R.h i ^ P) := by
    rintro ⟨s,y⟩ hy
    obtain ⟨hy₁,hy₂⟩ := SpatialJet.mem.mp hy
    exact hu _ (SpatialJet.mem.mpr ⟨hy₁,hy₂.trans hu₁⟩)
  exact (combine (t := t) hj (PairCubic.regular _ _ _) (zero_deriv _ _ _)
    (Real.rpow_nonneg hi.1.le _) hx hq _).trans
    ((add_le_add_left (add_le_add (hm t hu₂ x hx) hb₃) _).trans (accuracy hi.1 hb ht))

end Corner.PairSlice
