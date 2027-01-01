module
public import Resonant.FibreGradient.Potential

@[expose] public noncomputable section
namespace Corner.FibreGradient
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}
open FibreEnergy
open BallZero (Fourth)


lemma energy_pair (H : FibreInverse.DataAt G β u T)
    (hh : 0 < h) (hi : Inverts G β h c u T D) (x y : E n) :
    β.mass (mixed β (T y) (T x)) (solve G D (mixed β (T x) (T x))) =
      β.mass (mixed β (T x) (T x)) (solve G D (mixed β (T y) (T x))) := by
  exact test_symm hh (solves hi (mixed_mem H.weight (H.range y) (H.range x)))
    (solves hi (mixed_mem H.weight (H.range x) (H.range x))) |>.trans (β.comm _ _)

lemma derivative (H : FibreInverse.DataAt G β u T)
    (hh : 0 < h) (hi : Inverts G β h c u T D) (x y : E n) :
    HasDerivAt (fun t : ℝ => potential G D β c T (x + t • y)) ⟪y,gradient3 G D β c T x⟫ 0 := by
  obtain ⟨Q,V,hQ,hV⟩ := forms H D
  have h₁ := along_pair (along Q x y) (along V x y) β.mass
  have h₂ := ((h₁.const_mul c).neg.div_const 2)
  simp only [zero_smul,add_zero] at h₂
  convert h₂ using 1
  · funext s
    simp only [potential,fourth,hQ,hV,diagonal,Pi.neg_apply]
  rw [gradient3,real_inner_smul_right,dual_inner]
  simp only [map_add,ContinuousLinearMap.add_apply,hQ,hV,mix_comm β (T x) (T y)]
  rw [← energy_pair H hh hi x y,mix_adjoint,diagonal]
  ring

theorem gradient_eq (H : FibreInverse.DataAt G β u T)
    (hh : 0 < h) (hi : Inverts G β h c u T D) (x : E n) :
    gradient (potential G D β c T) x = gradient3 G D β c T x := by
  apply ext_inner_left ℝ
  intro y
  have ha : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have dh := (quartic H D c).smooth.differentiable (by simp)
  have he := (dh (x + (0:ℝ) • y)).hasFDerivAt.comp_hasDerivAt 0 ha
  rw [real_inner_comm,inner_gradient_left]
  have h₀ := he.unique (derivative H hh hi x y)
  simpa only [zero_smul,add_zero] using h₀

end Corner.FibreGradient
