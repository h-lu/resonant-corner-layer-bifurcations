module
public import Resonant.BandLeak.Separated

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

def peak (h r : ℝ) := (h/(h+|r-1|))^2

lemma distance (A : SurfaceSpec.Expansion s) (hh : 0 < h)
    (he : Bundle.Forbidden A h ξ₀ i) :
    |‖ξ₀‖-1| ≤ |‖ξ₀‖^2 - h^2 * A.val i| := by
  unfold Bundle.Forbidden at he
  have hp := norm_nonneg ξ₀
  split at he
  · rename_i hi
    rw [in_cut A hh,not_le] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hi)]
    exact (show -(‖ξ₀‖-1) ≤ -(‖ξ₀‖^2 - h^2 * A.val i) by nlinarith).trans (neg_le_abs _)
  rename_i hi
  rw [in_cut A hh] at he
  rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hi).le)]
  exact (show ‖ξ₀‖-1 ≤ ‖ξ₀‖^2 - h^2 * A.val i by nlinarith).trans (le_abs_self _)

namespace Bundle
variable (L : Bundle B ρ m) (A : SurfaceSpec.Expansion s)

lemma shell_bound :
    ∃ C > 0, ∀ p ∈ WavePhase.shell m, ∀ h ∈ Ioc (0:ℝ) 1,
      |L.trace A h p - L.main p| ≤ C*peak h ‖p‖ := by
  have hd : Divide B (WavePhase.shell m) L.J 1 := fun _ _ => ⟨contDiffAt_const,one_ne_zero⟩
  obtain ⟨C,hC,h₀⟩ := L.separated A (WavePhase.shell_compact m) hd 1
  obtain ⟨D,hD,h₁⟩ := PacketBand.sample_bound A (WavePhase.shell_compact m)
    (L.good _).reg (L.reg _)
  refine ⟨4*(C+2*D),by positivity,fun p hp h hh => L.deviation A _ _ fun I hI => ?_⟩
  have ht := hh.1
  let d := |‖p‖-1|
  have hn : 0 ≤ d := abs_nonneg _
  have he : 4*(C+2*D)*peak h ‖p‖ = (C+2*D) * (2*(h/(h+d)))^2 := by
    unfold peak d
    ring
  rw [he]
  by_cases hd' : h ≤ d
  · have hd₀ := ht.trans_le hd'
    have hq : d⁻¹*h ≤ 2*(h/(h+d)) := by
      field_simp
      linarith
    refine le_trans (b := C*(d⁻¹*h)^(2*1)) ?_
      (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hq 2)
        (sq_nonneg _) (by positivity))
    refine h₀ p hp h hh _ I fun i hi => ?_
    have hz := distance A ht (hI i hi)
    let e := ‖p‖^2 - h^2*A.val i
    have hp' : e ≠ 0 := abs_pos.mp (hd₀.trans_le hz)
    refine ⟨0,⟨le_rfl,zero_le_one⟩,e⁻¹,by rw [abs_inv]; exact (inv_le_inv₀ (abs_pos.mpr hp') hd₀).mpr hz,?_⟩
    intro y hy
    rw [L.shell p hp _ hy]
    exact (inv_mul_cancel₀ hp').symm
  have hh' : 1 ≤ 2*(h/(h+d)) := by
    field_simp
    linarith
  have he (θ) : ∑ i ∈ I, coeff A i (L.wave p h θ)^2 ≤ D :=
    h₁ p hp h θ I (fun _ => 0) fun _ _ => ⟨le_rfl,zero_le_one⟩
  simp only [intensity,Finset.sum_add_distrib]
  refine (add_le_add (he 0) (he (-(π/2)))).trans ?_
  exact le_trans (by linarith : D+D ≤ C+2*D)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh'))

end Bundle

end Corner.BandLeak
