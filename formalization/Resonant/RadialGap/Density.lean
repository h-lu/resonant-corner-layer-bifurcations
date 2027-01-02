module
public import Resonant.RadialGap.Window

@[expose] public noncomputable section
namespace Corner.RadialGap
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
open RadialGround
variable {δ ε M C : ℝ} {κ : Line → ℝ}
open Compression
variable {δ' : ℝ}

def excess (h δ : ℝ) (V f : Line) : Line :=
  (h^2 • (deriv f * deriv f) + V * (f*f)) - δ • (f*f)

lemma excess_cont (hc : ContinuousOn V₀ band) (hf : Profile f) (h δ : ℝ) :
    ContinuousOn (excess h δ V₀ f) band :=
  ((continuousOn_const.smul ((cont_deriv hf).mul (cont_deriv hf))).add
    (hc.mul (hf.cont.mul hf.cont))).sub (continuousOn_const.smul (hf.cont.mul hf.cont))

lemma excess_int (N : ℕ) (hc : ContinuousOn V₀ band) (hf : Profile f) (h δ : ℝ) :
    IntegrableOn (fun t => (1+t)^(N-1)*excess h δ V₀ f (1+t)) spanR := by
  have hr : MapsTo (fun t : ℝ => 1+t) spanC band := by
    rintro t ⟨hl,hr⟩
    exact ⟨by linarith,by linarith⟩
  have hu : ContinuousOn (fun t : ℝ => 1+t) spanC := continuousOn_const.add continuousOn_id
  exact (((hu.pow _).mul ((excess_cont hc hf _ _).comp hu hr)).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma excess_eq (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Profile f) (δ : ℝ) :
    radialInt N (excess h δ V₀ f) = ShellRadial.energy N h 0 V₀ f - δ * dot N f f := by
  have hd : ContinuousOn (h^2 • (deriv f * deriv f)) band :=
    continuousOn_const.smul ((cont_deriv hf).mul (cont_deriv hf))
  have ha : ContinuousOn (δ • (f*f)) band := continuousOn_const.smul (hf.cont.mul hf.cont)
  have hb := hc.mul (hf.cont.mul hf.cont)
  rw [excess,rad_sub N (hd.add hb) ha,rad_add N hd hb,rad_smul,rad_smul,
    energy_formula hN hh hc hf,show RadialGround.potential 0 V₀ = V₀ by funext x; simp [RadialGround.potential],
    dot,dot,add_comm]

lemma center_eq (hu : Counting.Lower (shell N) R c C h) (hw : w ∈ sphere N)
    (hV : radialPotential (R h) h V₀) (hf : Profile f) (δ : ℝ) :
    (∫ t in window (shell N), (1+t)^(N-1)*excess h δ V₀ f (1+t)) =
      NormalGap.energy (shell N) h w (shiftedLine f) +
      NormalGap.potentialEnergy (shell N) R h w (shiftedLine f) -
      δ * NormalGap.mass (shell N) w (shiftedLine f) := by
  have hl := local_shift N hf
  have hi := NormalGap.energy_int hl w h
  have hj := NormalGap.potential_int hu (sphere_sub hw) hl
  have hk := NormalGap.mass_int hl w
  have hl' := hi.integrable.add hj.integrable
  simp only [Pi.add_def] at hl'
  rw [NormalGap.energy,NormalGap.potentialEnergy,NormalGap.mass,← integral_const_mul,
    ← integral_add hi hj,← integral_sub hl' (hk.const_mul δ)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [jacobian hw,Z_eq hV hw (window_sub N ht),shifted_deriv,
    excess,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  unfold shiftedLine
  ring


end Corner.RadialGap
