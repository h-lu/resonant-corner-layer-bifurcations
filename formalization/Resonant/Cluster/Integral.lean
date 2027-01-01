module
public import Resonant.Cluster.Energy
public import Resonant.Reduce.Lift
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
lemma power_real (hw : Realizes B f w) (n : ℕ) :
    Realizes B (fun x => f x ^ n) (w^n) := by
  intro x
  dsimp only
  rw [hw x,ContinuousMap.pow_apply]

lemma weight_real (β : Weight B) (hw : Realizes B f w) :
    Realizes B (fun x => (β.field x)^2 * f x) (β.square*w) := by
  intro x
  dsimp only
  rw [hw x,ContinuousMap.mul_apply,β.sq_apply]

lemma weighted_real (β : Weight B) (c : Line) (h : ℝ)
    (hv : Realizes B f v) (hw : Realizes B g w) :
    weighted B.d β.field c h f g = c h * β.mass v w := by
  rw [weight_eq,β.represented (h := h) hv hw]

lemma cube_real (hw : Realizes B f w) :
    (∫ x in B.d.Ω, (f x)^3) = pair B (w^2) w := by
  rw [pair_rep (B := B) (f := fun x => f x ^ 2) (power_real hw 2) hw,Pairing]
  exact integral_congr_ae (Eventually.of_forall fun _ => pow_succ _ 2)

lemma integral_energy (β : Weight B) (hc : s^2 = c h)
    (hw : Realizes B f w) (hp : Realizes B (residual B.d U h) p)
    (hv : Realizes B (P B.d h (U h) f) v) :
    graphEnergy B.d U β.field c h f = energy s p w v := by
  have hi : Realizes B (Tphys B.d U β.field h f) (β.square*v) := weight_real β hv
  rw [graphEnergy,weighted_real β c h hw hi,weighted_real β c h (weight_real β hp) hw,
    β.comm w (β.square*v),β.mass_sq,β.mass_sq,cube_real hw,Folds.pair_comm v w,energy,hc]
  ring

lemma action_real (hh : 0 < h) (hu : ClassicalField B.d (U h))
    (hr : Realizes B (U h) u) (hf : ClassicalField B.d f) (hw : Realizes B f w)
    (he : Acts h u w v) : Realizes B (P B.d h (U h) f) v := by
  obtain ⟨A⟩ := resolution B hh hu
  have ha : A.base = u := ContinuousMap.ext hr
  rw [← ha] at he
  exact A.action hf hw he

lemma GraphAt.integral (H : GraphAt β h u T s p W G ξ) {F : E k → Field N}
    (hc : s^2 = c h) (hu : ClassicalField B.d (U h))
    (hr : Realizes B (U h) u) (hp : Realizes B (residual B.d U h) p)
    (hf : ∀ᶠ η in 𝓝 ξ, ClassicalField B.d (F η) ∧ Realizes B (F η) (W η)) :
    G ξ = _root_.gradient (fun η => graphEnergy B.d U β.field c h (F η)) ξ := by
  have he : (fun η => graphEnergy B.d U β.field c h (F η)) =ᶠ[𝓝 ξ]
      (fun η => energy s p (W η) (action β T s p W G η)) := by
    filter_upwards [hf,H.near] with η h₁ h₂
    exact integral_energy β hc h₁.2 hp (action_real H.pos hu hr h₁.1 h₁.2 h₂.2)
  rw [H.gradient]
  apply ext_inner_right ℝ
  intro η
  rw [inner_gradient_left,inner_gradient_left,he.fderiv_eq]


end Corner.Cluster
