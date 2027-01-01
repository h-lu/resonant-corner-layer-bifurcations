module
public import Resonant.CompareLevel.Compress

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}
variable {s : SurfaceSpec.DataSet B (h^2) V 1} {t : Setup B.d U h 1 1}
  (H : Ready P v τ B.D U W χ h) (hm : SurfaceSpec.Matches s v W h)

lemma physical_norm (t : Setup B.d U h 1 1) (hf : Test B u₁ f) :
    ‖t.K u₁‖^2 = Pairing B.d f f := by
  rw [← real_inner_self_eq_norm_sq,t.K_mass hf.read hf.read]
  simp [weighted,fieldJet,Pairing]

lemma physical_eq (t : Setup B.d U h 1 1) (hf : Test B u₁ f) (l : ℝ) :
    TubeCost.form B.d U h l f = t.Q u₁ u₁ - l*‖t.K u₁‖^2 := by
  have hg := Counting.grad hf.1
  have hc := Counting.cont hf.1
  have hi : IntegrableOn (fun x => h^2 * ⟪gradient f x,gradient f x⟫ +
      Z B.d U h x * f x * f x) B.d.Ω :=
    Counting.int t.geom ((continuousOn_const.mul (hg.inner hg)).add ((t.z_cont.mul hc).mul hc))
  have hj : IntegrableOn (fun x => f x*f x) B.d.Ω := Counting.int B.hd (hc.mul hc)
  rw [physical_norm t hf,t.Q_integral hf.read hf.read,Pairing,← integral_const_mul]
  refine Eq.trans ?_ (integral_sub hi (hj.const_mul l))
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [Virial.weak,fieldJet]
  ring

lemma surface_norm (s : SurfaceSpec.DataSet B (h^2) V 1) (hf : B.Reads ξ f) :
    ‖s.K ξ‖^2 = surfacePair B.D f f := by
  rw [← real_inner_self_eq_norm_sq,s.classical_pair hf hf]

include hm
lemma potential_cont : ContinuousOn (RadialCost.potential v B.d W h) B.D :=
  s.hV.congr (fun _ hy => (hm.first _ hy).symm)

lemma surface_eq (hf : B.Reads ξ f) (l : ℝ) :
    TubeCost.energy v B.d B.D W h l f = s.Q ξ ξ - l*‖s.K ξ‖^2 := by
  have hg := Surface.grad_cont B.hd B.label hf.1
  have hc := hf.1.cont
  have hi := (Surface.integral B.hd B.label (hg.inner (𝕜 := ℝ) hg)).const_mul (h^2)
  have hj := Surface.integral B.hd B.label ((s.hV.mul hc).mul hc)
  have hk := (Surface.integral B.hd B.label (hc.mul hc)).const_mul l
  erw [surface_norm s hf,s.integral hf hf,Surface.form,Surface.energy,surfacePair,surfacePair,
    ← integral_const_mul,← integral_const_mul,← integral_add hi hj,← integral_sub (hi.add hj) hk]
  apply setIntegral_congr_fun B.measurable
  intro y hy
  simp only [TubeCost.value,Pi.add_apply,Pi.mul_apply,Surface.grad,hm.first y hy,
    RadialCost.potential,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq]
  ring

include H
lemma above (t : Setup B.d U h 1 1) (hx : Lift v B τ χ h ξ u₁) (he : l ∈ Icc (-P.A) P.gap) :
    ‖s.K ξ‖^2 ≤ 2 * ‖t.K u₁‖^2 ∧
    t.Q u₁ u₁ - l*‖t.K u₁‖^2 ≤
      (1+P.right B.d*h^2) * (s.Q ξ ξ - l*‖s.K ξ‖^2) + P.above B.d*h^2*‖s.K ξ‖^2 := by
  obtain ⟨f,hf,hu⟩ := hx
  rw [← physical_eq t hu,← surface_eq hm hf,physical_norm t hu,surface_norm s hf]
  exact ⟨H.trial_pair hf.1,H.above (potential_cont hm) hf.1 he⟩

lemma below (t : Setup B.d U h 1 1) (hx : Down v B χ h u₁ ξ) (he : l ∈ Icc (-P.A) P.gap) :
    (1-P.left*h^2)*(s.Q ξ ξ - l*‖s.K ξ‖^2) ≤ t.Q u₁ u₁ - l*‖t.K u₁‖^2 +
      P.below*h^2*‖t.K u₁‖^2 := by
  obtain ⟨f,hu,hξ⟩ := hx
  have hf := s.identify hξ (TangentCost.amplitude_c2 H.cal B.hd B.label H.cut H.pos hu.1)
  rw [← physical_eq t hu,← surface_eq hm hf,physical_norm t hu]
  exact H.below (potential_cont hm) hu.1 he

end Corner.CompareLevel
