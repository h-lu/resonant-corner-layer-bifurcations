module
public import Resonant.Dilation.Parameters

@[expose] public noncomputable section
namespace Corner.Dilation
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000
open Germ Quadratic ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : Param A} {s t : ℝ}

omit [CompleteSpace A] in
lemma input_loc : Tendsto (data (A := A)) (𝓝 0) (𝓝 0) := by
  simpa only [data_zero] using data_reg.continuous.tendsto (0:Arg A)

lemma state_loc : Tendsto (fun z : Triple A =>
    ((data (outer z)).1,z.1.2 • W (innerArg z))) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (W (A := A)) (𝓝 0) (𝓝 0) := by
    simpa only [W_zero] using (W_reg (A := A)).continuousAt.tendsto
  have ht : Tendsto (fun z : Triple A => z.1.2 • W (innerArg z)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using! ((continuous_fst.snd.tendsto (0:Triple A)).smul
      (h.comp inner_loc))
  exact ((continuous_fst.tendsto _).comp (input_loc.comp outer_loc)).prodMk_nhds ht

omit [CompleteSpace A] in
lemma op_inner (z : Triple A) : (data (innerArg z)).1 = z.1.2 • (data (outer z)).1 :=
  smul_comm (δ z.1.1 ^ 3) z.1.2 (op z.1.1)

omit [CompleteSpace A] in
lemma input_outer (z : Triple A) : (data (outer z)).2 = z.1.2 • (data (innerArg z)).2 := by
  change (z.1.2*z.2) • vec z.1.1 + δ z.1.1^3 • (z.1.2 • force z.1.1) =
    z.1.2 • (z.2 • vec z.1.1 + δ z.1.1^3 • force z.1.1)
  rw [smul_add,smul_smul z.1.2 z.2,smul_comm (δ z.1.1 ^ 3)]

lemma wave : ∀ᶠ z in 𝓝 (0:Triple A), W (outer z) = z.1.2 • W (innerArg z) := by
  filter_upwards [state_loc.eventually recovers,(input_loc.comp inner_loc).eventually solves]
    with z he hs
  change root ((data (outer z)).1,z.1.2 • W (innerArg z) +
    (data (outer z)).1 ((z.1.2 • W (innerArg z))^2)) = _ at he
  change W (innerArg z) + (data (innerArg z)).1 (W (innerArg z)^2) = (data (innerArg z)).2 at hs
  rw [W,← Prod.eta (data (outer z)),input_outer,← hs,op_inner,
    smul_apply,smul_add,smul_smul,← sq,
    ← map_smul,← smul_pow]
  exact he

lemma response : ∀ᶠ z in 𝓝 (0:Triple A), Z (outer z) = z.1.2 • Z (innerArg z) := by
  filter_upwards [wave] with z hz
  rw [Z,hz,Z]
  change z.1.2 • force z.1.1 - op z.1.1 ((z.1.2 • W (innerArg z))^2) =
    z.1.2 • (force z.1.1 - (z.1.2 • op z.1.1) (W (innerArg z)^2))
  rw [smul_sub,smul_pow,map_smul,smul_apply,smul_smul,← sq]


end Corner.Dilation
