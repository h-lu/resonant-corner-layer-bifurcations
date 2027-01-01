module
public import Resonant.BandLeak.Outer

@[expose] public noncomputable section
namespace Corner.BandLeak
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
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
open PacketTrace (coeff normSq mode)
open PacketBand (osc principal Amp Phase Regular Divide packet Separates)
variable {J : Set (E N)} {K : Set (E m)} {ξ₀ η₀ : E m}
  {amp S : E m × E N → ℝ} {den : PacketBand.Args (E m) N → ℝ}
variable {L : Bundle B ρ m}

def bump (m : ℕ) (h : ℝ) (p : E m) :=
  (closedBall 0 2).indicator (fun q : E m => peak h ‖q‖) p

def profile (m : ℕ) (h : ℝ) (p : E m) :=
  bump m h p + h * WaveDecay.envelope m ‖p‖

lemma bump_nn (m : ℕ) (h : ℝ) (p : E m) : 0 ≤ bump m h p :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma profile_nn (hh : 0 < h) (p : E m) : 0 ≤ profile m h p :=
  add_nonneg (bump_nn _ _ _) (by unfold WaveDecay.envelope; positivity)

lemma profile_mid (hh : 0 < h) (hp : ‖ξ₀‖ ≤ 2) : peak h ‖ξ₀‖ ≤ profile m h ξ₀ := by
  rw [profile,bump,indicator_of_mem (by simpa)]
  exact le_add_of_nonneg_right (by unfold WaveDecay.envelope; positivity)

lemma profile_large (hh : h ∈ Ioc (0:ℝ) 1) (hp : 2 ≤ ‖ξ₀‖) :
    (min 1 (4/‖ξ₀‖) * h)^(2*(m+1)) ≤ 8^(m+1) * profile m h ξ₀ := by
  let t := min 1 (4/‖ξ₀‖)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left ..
  have he : t ≤ 8/(1+‖ξ₀‖) := by
    apply le_trans (min_le_right ..)
    have h₀ : 0 < ‖ξ₀‖ := by linarith
    exact (div_le_div_iff₀ h₀ (by positivity)).mpr (by linarith)
  have h₀ := hh.1
  have hv : (t*h)^(2*(m+1)) ≤ (8/(1+‖ξ₀‖))^(m+1) * h := by
    rw [mul_pow]
    exact mul_le_mul
      ((pow_le_pow_of_le_one ht ht' (by omega : m+1 ≤ 2*(m+1))).trans
        (pow_le_pow_left₀ ht he _))
      (pow_le_of_le_one h₀.le hh.2 (by omega : 2*(m+1) ≠ 0)) (by positivity) (by positivity)
  refine hv.trans ?_
  rw [div_pow,profile,mul_add]
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (bump_nn _ _ _))
  unfold WaveDecay.envelope
  exact le_of_eq (by ring)

theorem Bundle.pointwise (L : Bundle B ρ m) (A : SurfaceSpec.Expansion s) :
    ∃ C > 0, ∀ h ∈ Ioc (0:ℝ) 1, ∀ p,
      |L.trace A h p - L.main p| ≤ C*profile m h p := by
  obtain ⟨C,hC,h₁⟩ := L.inner_bound A
  obtain ⟨D,hD,h₂⟩ := L.shell_bound A
  obtain ⟨K,hK,h₃⟩ := L.large A (m+1)
  refine ⟨4*C+D+K*8^(m+1),by positivity,fun h hh p => ?_⟩
  have hn := profile_nn hh.1 p
  have ht : 0 < K*8^(m+1) := by positivity
  rcases le_total 2 ‖p‖ with hp|hp
  · refine (h₃ p hp h hh).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (profile_large hh hp) hK.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hn
  have he := profile_mid hh.1 hp
  rcases le_total (1/2) ‖p‖ with hl|hl
  · exact (h₂ p ⟨hl,hp⟩ h hh).trans
      (mul_le_mul (by linarith) he (sq_nonneg _) (by positivity))
  have h₀ := hh.1
  have hu : h ≤ 2*(h/(h+|‖p‖-1|)) := by
    rw [abs_of_nonpos (by linarith : ‖p‖-1 ≤ 0)]
    have hx : 0 < h + -(‖p‖-1) := by linarith
    field_simp
    linarith [norm_nonneg p,hh.2]
  have hj : h^2 ≤ 4 * peak h ‖p‖ :=
    (pow_le_pow_left₀ h₀.le hu 2).trans_eq (by unfold peak; ring)
  refine (h₁ p hl h hh).trans ?_
  have hz := mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left he
    (by norm_num))) hC.le
  linarith only [hz,mul_nonneg ht.le hn,mul_nonneg hD.le hn]

end Corner.BandLeak
