module
public import Resonant.RadialGround.Absolute

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

lemma sm_square (a : ℝ) (f : Line) : smoothAbs a f * smoothAbs a f = a^2 • (1:Line) + f*f := by
  funext r
  simp only [Pi.mul_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,mul_one,← sq,sq_abs,Pi.pow_apply]

lemma sm_mass (N : ℕ) (a : ℝ) (hf : Profile f) :
    dot N (smoothAbs a f) (smoothAbs a f) = a^2 * radialInt N 1 + dot N f f := by
  have hh : ContinuousOn (a^2 • (1:Line)) band := continuousOn_const.smul continuousOn_const
  rw [dot,sm_square,rad_add N hh (hf.cont.mul hf.cont),rad_smul,dot]

lemma sm_energy (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (ha : 0 < a) (hf : Profile f) (L : ℝ) :
    ShellRadial.energy N h L V₀ (smoothAbs a f) ≤
      a^2 * radialInt N (potential L V₀) + ShellRadial.energy N h L V₀ f := by
  have hu := sm_profile ha hf
  have hp := potential_cont hc L
  have hsm : ContinuousOn (a^2 • potential L V₀) band := continuousOn_const.smul hp
  rw [energy_formula hN hh hc hu,energy_formula hN hh hc hf,sm_square,mul_add,
    mul_smul_comm,mul_one,rad_add N hsm (hp.mul (hf.cont.mul hf.cont)),rad_smul,← add_assoc]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact rad_mono N ((cont_deriv hu).mul (cont_deriv hu)) ((cont_deriv hf).mul (cont_deriv hf))
    (fun _ hr => by simpa only [Pi.mul_apply,sq] using sm_bound ha hf (inner_band hr))

lemma sm_pair (N : ℕ) (hf : Profile f) (hg : ContinuousOn g band) :
    Tendsto (fun a => dot N (smoothAbs a f) g) (𝓝[>] (0:ℝ))
      (𝓝 (dot N (fun r => |f r|) g)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have he : Tendsto (fun a : ℝ => a * C * radialInt N 1) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.mul_const C).mul_const (radialInt N 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  have hh : 0 < a := ha
  rw [Real.norm_eq_abs,← dot_sub N (sm_profile hh hf).cont hf.cont.abs hg,dot]
  apply rad_norm_bound N (((sm_profile hh hf).cont.sub hf.cont.abs).mul hg)
  intro r hr
  have ht := sandwich hh f r
  simp only [Pi.mul_apply,Pi.sub_apply,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_mul (by linarith [ht.2]) (hC r (inner_band hr)) (abs_nonneg _) hh.le


end Corner.RadialGround
