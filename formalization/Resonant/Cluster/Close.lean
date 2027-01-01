module
public import Resonant.Cluster.SpatialGreen
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {j : ℕ} {f₀ g₀ : ι → Y → X B} {V₀ : ι → Y → E k} {A₀ : ι → Y → Frame B k}

lemma Approach.good_near (C : Approach R τ P₀ σ ζ) :
    ∀ᶠ i in R.l, ∀ᶠ z in 𝓝 (atPair τ ζ i), (P₀ i z.1).Good (σ i) z.2 := by
  filter_upwards [(C.source_path 0).reg,C.nz,
    C.lim.eventually (eventually_eventually_nhds.mpr
      (Quadratic.regular.and (Quadratic.solves.and Quadratic.bound)))] with i hr hi hh
  have hn := Complex.ofReal_ne_zero.mpr hi
  filter_upwards [hr.continuousAt.eventually hh] with z hz
  exact ⟨hz.1,Quadratic.equation hn hz.2.1,Quadratic.estimate hn hz.2.2⟩

namespace System
variable {Q₀ : System B k} {a₀ : ComplexAmp k}

lemma Good.real_correction (H : Q₀.Good r a₀) :
    (field B).re (Q₀.zC r a₀) =
      -Q₀.inv (Q₀.error + (((field B).re (Q₀.wave r a₀))^2 - ((field B).im (Q₀.wave r a₀))^2)) := by
  have he := H.real_eq
  rw [re_sq] at he
  rw [zC,map_sub,liftC,RealForm.re_extend,← he,sub_add_eq_sub_sub,sub_self,zero_sub]

lemma Good.imag_correction (H : Q₀.Good r a₀) :
    (field B).im (Q₀.zC r a₀) =
      -Q₀.inv ((2:ℝ) • ((field B).re (Q₀.wave r a₀) * (field B).im (Q₀.wave r a₀))) := by
  have he := H.imag_eq
  rw [im_sq] at he
  rw [zC,map_sub,liftC,RealForm.im_extend,← he,sub_add_eq_sub_sub,sub_self,zero_sub]

lemma real_decomposition (Q₀ : System B k) (r : ℝ) (ζ : ComplexAmp k) :
    (field B).re (Q₀.wave r ζ) = Q₀.frame ((amp k).re ζ) + (field B).re (Q₀.zC r ζ) := by
  rw [zC,map_sub,liftC,RealForm.re_extend,add_sub_cancel]

lemma imag_decomposition (Q₀ : System B k) (r : ℝ) (ζ : ComplexAmp k) :
    (field B).im (Q₀.wave r ζ) = Q₀.frame ((amp k).im ζ) + (field B).im (Q₀.zC r ζ) := by
  rw [zC,map_sub,liftC,RealForm.im_extend,add_sub_cancel]
end System


end Corner.Cluster
