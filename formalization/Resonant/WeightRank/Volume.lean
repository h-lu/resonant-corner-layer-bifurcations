module
public import Resonant.WeightRank.Ranks

@[expose] public noncomputable section
namespace Corner.WeightRank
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
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}

def mass (B : Sheet N) (ρ : Field N) :=
  omega (N-1) * ∫ y in B.D, (ρ y) ^ (((N-1 : ℕ) : ℝ)/2) ∂area N

def Sharp (A : SurfaceSpec.Expansion s) : Prop :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
    |(2*Real.pi*h)^(N-1) * (count A h:ℝ) - mass B ρ| ≤ C*h

lemma mass_pos (s : DataSet B 1 0 ρ) : 0 < mass B ρ := by
  apply mul_pos (omega_pos _)
  have hi := Surface.integral B.hd B.label
    (s.hw.rpow_const (fun y hy => Or.inl (s.weight y hy).ne')
      (p := ((N-1 : ℕ) : ℝ)/2))
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · obtain ⟨y,hy⟩ := s.ne
    have hp : 0 < area N B.D := by simpa using Surface.pos B.hd B.label hy univ_mem
    exact hp.trans_le (measure_mono (fun z hz =>
      ⟨(Real.rpow_pos_of_pos (s.weight z hz) _).ne',hz⟩))
  filter_upwards [ae_restrict_mem B.measurable] with y hy
  exact Real.rpow_nonneg (s.weight y hy).le _

lemma data (hv : Calibrated v) (B : Sheet N) (hne : B.D.Nonempty) :
    DataSet B 1 0 (alpha v B.d) :=
  ⟨hne,one_pos,fun _ _ => contDiffAt_const,fun y hy => Effective.alpha_reg B.hd v y (B.label.1 hy),
    fun y hy => mul_pos hv.a_pos (Real.rpow_pos_of_pos (B.hd.positive y (B.label.1 hy)) _)⟩

lemma normalize (hv : Calibrated v) (B : Sheet N) (hh : 0 < h) :
    (2*Real.pi*h)^(N-1) * leading v B.d B.D h = mass B (alpha v B.d) := by
  have he : (∫ y in B.D, alpha v B.d y ^ (((N-1 : ℕ) : ℝ)/2) ∂area N) =
      v.a ^ (((N-1 : ℕ) : ℝ)/2) * ∫ y in B.D, (B.d.κ y)^(((N-1 : ℕ) : ℝ)/3) ∂area N := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun B.measurable fun y hy => ?_
    have hp := B.hd.positive y (B.label.1 hy)
    rw [alpha,Real.mul_rpow hv.a_pos.le (Real.rpow_nonneg hp.le _),← Real.rpow_mul hp.le,
      show 2/3 * (((N-1 : ℕ) : ℝ)/2) = ((N-1 : ℕ) : ℝ)/3 by ring]
  unfold leading mass
  dsimp
  rw [he]
  field_simp

end Corner.WeightRank
