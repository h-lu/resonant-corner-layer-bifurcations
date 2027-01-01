module
public import Resonant.Scalar.Scale

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {z : Core A × ℝ}

def pure (u : Core A) : Param A := ((u,0),0)
def aux (z : Core A × ℝ) : Input ℝ A :=
  (z.2 • (δ (pure z.1)^3 • op (pure z.1)),vec (pure z.1))

omit [CompleteSpace A] in
lemma pure_reg : ContDiff ℝ ω (pure (A := A)) :=
  (contDiff_id.prodMk contDiff_const).prodMk contDiff_const

omit [CompleteSpace A] in
lemma aux_reg : ContDiff ℝ ω (aux (A := A)) :=
  let hb : ContDiff ℝ ω (fun z : Core A × ℝ => δ (pure z.1)^3 • op (pure z.1)) :=
    (contDiff_fst.fst.fst.pow 3).smul contDiff_fst.snd.fst.fst
  (contDiff_snd.smul hb).prodMk contDiff_fst.snd.fst.snd

omit [CompleteSpace A] in
lemma aux_zero : aux (0:Core A × ℝ) = 0 := by
  apply Prod.ext
  · exact zero_smul ℝ (δ (pure (0 : Core A))^3 • op (pure (0:Core A)))
  · rfl

def U (z : Core A × ℝ) := root (aux z)
def V (z : Core A × ℝ) := -op (pure z.1) (U z ^ 2)
def cubic (z : Core A × ℝ) : ℝ :=
  test (pure z.1) ((2:ℝ) • (vec (pure z.1) * V z) +
    (z.2*δ (pure z.1)^3) • V z^2)

lemma U_reg : ContDiffAt ℝ ω (U (A := A)) 0 :=
  ContDiffAt.comp (g := root) 0 (by rw [aux_zero]; exact root_local.smooth) aux_reg.contDiffAt

lemma V_reg : ContDiffAt ℝ ω (V (A := A)) 0 :=
  (contDiffAt_fst.snd.fst.fst.clm_apply (U_reg.pow 2)).neg

lemma cubic_reg : ContDiffAt ℝ ω (cubic (A := A)) 0 :=
  contDiffAt_fst.snd.snd.clm_apply
    (((contDiffAt_const (c := (2:ℝ))).smul (contDiffAt_fst.snd.fst.snd.mul V_reg)).add
      ((contDiffAt_snd.mul (contDiffAt_fst.fst.fst.pow 3)).smul (V_reg.pow 2)))

lemma W_aux : ∀ᶠ z in 𝓝 (0:Core A × ℝ), W (pure z.1,z.2) = z.2 • U z := by
  let b := fun z : Core A × ℝ => δ (pure z.1)^3 • op (pure z.1)
  have ht : Tendsto (aux (A := A)) (𝓝 0) (𝓝 0) := by
    simpa only [aux_zero] using aux_reg.continuous.tendsto (0:Core A × ℝ)
  have hb : ContDiff ℝ ω b :=
    (contDiff_fst.fst.fst.pow 3).smul contDiff_fst.snd.fst.fst
  have hi : Tendsto (fun z => (b z,z.2 • U z)) (𝓝 0) (𝓝 0) := by
    have ha : b 0 = 0 := by unfold b; simp [δ,pure]; exact zero_smul ℝ (op (pure (0:Core A)))
    simpa only [ha,Prod.snd_zero,zero_smul] using!
      (hb.continuous.tendsto 0).prodMk_nhds ((continuous_snd.tendsto 0).smul U_reg.continuousAt.tendsto)
  filter_upwards [ht.eventually solves,hi.eventually recovers] with z hs hr
  change U z + (z.2 • b z) (U z ^ 2) = vec (pure z.1) at hs
  change root (b z,z.2 • U z + b z ((z.2 • U z)^2)) = _ at hr
  rw [← scale_eq,hs] at hr
  change root (b z,z.2 • vec (pure z.1) + δ (pure z.1)^3 • (0:A)) = _
  rwa [smul_zero,add_zero]


lemma pure_slice : ∀ᶠ z in 𝓝 (0:Core A × ℝ),
    f (pure z.1,z.2) = z.2^2 + z.2^3 * cubic z := by
  filter_upwards [W_aux] with z hw
  have hZ : Z (pure z.1,z.2) = z.2^2 • V z := by
    change (0:A) - op (pure z.1) (W (pure z.1,z.2)^2) = _
    rw [hw,smul_pow,map_smul,zero_sub,V,smul_neg]
  have he : change (pure z.1,z.2) = z.2^3 • ((2:ℝ) • (vec (pure z.1) * V z) +
      (z.2*δ (pure z.1)^3) • V z^2) := by
    rw [change,hZ,smul_pow,mul_smul_comm]
    dsimp only
    module
  change 0 + 0 * z.2 + z.2^2 + test (pure z.1) (change (pure z.1,z.2)) = _
  rw [zero_mul,zero_add,zero_add,he,map_smul,smul_eq_mul]
  rfl

end Corner.ScalarModel
