module
public import Resonant.MovingJet.Radial

@[expose] public noncomputable section
namespace Corner.MovingJet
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
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}
open JetEnergy
variable {P₀ : Cluster.System B k}
open BlockSpeed
variable {W₁ : ℝ → E k → E k} {Q₁ : E k → E k} {d₀ : ℝ}
open RadialJet

def Ends (H p t : ℝ) := |t| ≤ H ^ p ∧ H ^ p/2 ≤ |t|

lemma Ends.nonzero (ht : Ends H p' t) (hh : 0 < H) : t ≠ 0 :=
  abs_pos.mp ((half_pos (Real.rpow_pos_of_pos hh p')).trans_le ht.2)

lemma small_origin (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (hp : P ≤ p') (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ t, Ends (R.h i) p' t →
      ‖(A₁ i).chart.G t 0‖ ≤ ε * |t| * Real.sqrt |t| := by
  filter_upwards [BlockSpeed.zero D ((p'+p')+1),R.scale,
    R.zero.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with i hi hs he t ht
  refine (hi t (ht.1.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp))).trans ?_
  rw [Real.rpow_add_one hs.1.ne',Real.rpow_add hs.1]
  refine le_trans (mul_le_mul_of_nonneg_left he.le (mul_self_nonneg _)) ?_
  have h₁ : |t| ≤ 1 := ht.1.trans (Real.rpow_le_one hs.1.le hs.2 (D.time.le.trans hp))
  have h₂ : |t| ≤ Real.sqrt |t| := Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg t])
  have hh : R.h i ^ p' ≤ 2*|t| := by linarith [ht.2]
  calc
    _ ≤ 2*|t| * (2*Real.sqrt |t|) * (ε/4) := by
      have := hs.1
      gcongr
      exact hh.trans (by gcongr)
    _ = _ := by ring

def Linearized (W F : E k → E k) (a t r ε : ℝ) :=
  ∀ x, ‖x‖ ≤ r →
    ‖fderiv ℝ W x - (scalar k a + fderiv ℝ F x)‖ ≤ ε*(|t| + ‖x‖^2)

lemma planar (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (h : Origin R A₁ (fun _ => radial b)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in R.l, ∀ t,
      Ends (R.h i) p t → Linearized ((A₁ i).chart.G t) (radial b) (2*ν₀.a*t) t
        (R.h i ^ T) ε := by
  filter_upwards [SpatialJet.close D (fixed R (smooth_radial b)) h,
    mixed_bound D 0,eventually_ge_atTop L] with T hT hM hL
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop (9:ℝ)] with p hp hp' ε hε
  have he : 0 < ε/4 := by positivity
  filter_upwards [hT ε hε (p+1),hM _ he,BlockSpeed.slope_speed D G hc hp hp' he,
    R.scale,SpatialJet.chart D,R.zero.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))]
    with i hq hm hs hi hu hb t ht x hx
  have h₁ := hm t (ht.1.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hp)) x hx
  have h₂ := hs t ht.1 ht.2
  rw [Real.rpow_zero,mul_one] at h₁
  have hj : SpatialJet.Smooth (A₁ i).chart.G (R.h i ^ T) (R.h i ^ P) := by
    rintro ⟨s,y⟩ hy
    obtain ⟨hy₁,hy₂⟩ := SpatialJet.mem.mp hy
    exact hu _ (SpatialJet.mem.mpr
      ⟨hy₁,hy₂.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hL)⟩)
  refine (combine (t := t) hj (smooth_radial b) (deriv_zero b)
    (Real.rpow_nonneg hi.1.le _) hx hq _).trans ?_
  rw [Real.rpow_add_one hi.1.ne']
  change ‖fderiv ℝ ((A₁ i).chart.G t) 0 - _‖ ≤ _ at h₂
  linarith [mul_le_mul_of_nonneg_left hb.le (Real.rpow_nonneg hi.1.le p),
    mul_le_mul_of_nonneg_left ht.2 hε.le]

end Corner.MovingJet
