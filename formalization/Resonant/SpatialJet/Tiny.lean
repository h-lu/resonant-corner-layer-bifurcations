module
public import Resonant.SpatialJet.Descent

@[expose] public noncomputable section
namespace Corner.SpatialJet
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
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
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
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}
variable {F₁ : ι → E k → E k}

lemma valueTime (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p → ∀ x, ‖x‖ ≤ R.h i ^ L →
      ‖(A₁ i).chart.G t x - (A₁ i).chart.G 0 x‖ ≤ ε * R.h i ^ K := by
  filter_upwards [temporal D 0 K hε] with p hp
  filter_upwards [hp] with i hi t ht x hx
  have h := hi t ht x hx
  rwa [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    Function.comp_apply,← map_sub,LinearIsometryEquiv.norm_map] at h

def Small (R : Regime ι) (A : ι → ChartData B k) (F : ι → E k → E k)
    (T a b : ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, Close ((A i).chart.G 0 - F i) (R.h i ^ T)
    (R.h i ^ K) (b * R.h i ^ a)

def Lower (R : Regime ι) (F : ι → E k → E k) (a b : ℝ) :=
  ∀ᶠ i in R.l, ∀ x : E k, 2*(b*R.h i^a)*‖x‖^3 ≤ ‖F i x‖

lemma tiny (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (hs : Small R A₁ F₁ T' a b) (hl : Lower R F₁ a b)
    (hb : 0 < b) (ht : L ≤ T') :
    TinyRoots R T' A₁ := by
  intro K
  let J := a+K*3
  filter_upwards [valueTime D J (show 0 < b/2 by positivity)] with p hp
  filter_upwards [R.scale,hs (J+1),hl,hp,R.zero.eventually (gt_mem_nhds
    (show 0 < b/6 by positivity))] with i hi hq hu hw hj t hm x hx
  have h₁ := (hq x hx.1).1
  rw [Pi.sub_apply,Real.rpow_add_one hi.1.ne'] at h₁
  have h₂ := hw t hm x (hx.1.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 ht))
  rw [hx.2,zero_sub,norm_neg] at h₂
  have h₃ := (hu x).trans (norm_le_norm_sub_add _ ((A₁ i).chart.G 0 x))
  rw [norm_sub_rev] at h₃
  have h₄ : b * R.h i ^ a * ‖x‖^3 ≤ b * R.h i ^ J := by
    have hg := mul_le_mul_of_nonneg_left hj.le (Real.rpow_nonneg hi.1.le J)
    linarith
  unfold J at h₄
  rw [Real.rpow_add hi.1,← mul_assoc,show K*3=K*(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast hi.1.le] at h₄
  by_contra! h'
  exact (not_lt_of_ge h₄) (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h' (Real.rpow_nonneg hi.1.le _) (by decide))
    (mul_pos hb (Real.rpow_pos_of_pos hi.1 _)))

end Corner.SpatialJet
