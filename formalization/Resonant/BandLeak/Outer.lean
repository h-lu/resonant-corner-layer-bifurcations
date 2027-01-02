module
public import Resonant.BandLeak.Shell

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

namespace Bundle
variable (L : Bundle B ρ m) (A : SurfaceSpec.Expansion s)

lemma outer_sum (k : ℕ) :
    ∃ C > 0, ∀ p : E m, ‖p‖ ∈ Icc (2:ℝ) 4 → ∀ h ∈ Ioc (0:ℝ) 1, ∀ I : Finset ℕ,
      (∀ i ∈ I, i ∈ cut A h) → ∑ i ∈ I, L.intensity A h p i ≤ C*h^(2*k) := by
  let f (z : PacketBand.Args (E m) N) := L.symbol (z.1.1,z.2)-z.1.2
  let K := {p : E m | ‖p‖ ∈ Icc (2:ℝ) 4}
  have hk : IsCompact K :=
    (isCompact_closedBall (0:E m) 4).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun p hp => mem_closedBall.mpr (by rw [dist_zero_right]; exact hp.2)
  have hd : Divide B K L.J f := by
    intro z hz
    have hs := L.sym_reg s z.1.1 hz.2.1
    refine ⟨(hs.comp (f := fun w : PacketBand.Args (E m) N => (w.1.1,w.2)) z
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd,?_⟩
    have ht : 2 ≤ L.symbol (z.1.1,z.2) := L.outer _ hz.1.1 _ hz.2
    unfold f
    linarith [hz.1.2.2]
  obtain ⟨C,hC,h₀⟩ := L.separated A hk hd k
  refine ⟨C,hC,fun p hp h hh I hI => ?_⟩
  have he (i) (hi : i ∈ I) : L.Gap A f p h 1 i := by
    refine ⟨h^2*A.val i,⟨mul_nonneg (sq_nonneg _) (PacketTrace.nonnegative A i),
      (in_cut A hh.1 i).mp (hI i hi)⟩,1,by simp,fun _ _ => (one_mul _).symm⟩
  simpa using h₀ p hp h hh 1 I he

lemma dilation (hp : 4 ≤ ‖ξ₀‖) (h : ℝ) (i : ℕ) :
    L.intensity A h ξ₀ i = L.intensity A (4/‖ξ₀‖*h) ((4/‖ξ₀‖) • ξ₀) i := by
  have hh : 0 < ‖ξ₀‖ := by linarith
  have he (θ) : coeff A i (L.wave ξ₀ h θ) =
      coeff A i (L.wave ((4/‖ξ₀‖) • ξ₀) (4/‖ξ₀‖*h) θ) := by
    apply PacketBand.coeff_eq
    intro y hy
    obtain ⟨ha,hs⟩ := L.linear ξ₀ hp _ hy
    simp only [wave,PacketBand.test,osc,ha,hs,mul_div_mul_left _
      _ (show (4:ℝ)/‖ξ₀‖ ≠ 0 by positivity)]
  rw [intensity,intensity,he 0,he (-(π/2))]

lemma large (k : ℕ) :
    ∃ C > 0, ∀ p : E m, 2 ≤ ‖p‖ → ∀ h ∈ Ioc (0:ℝ) 1,
      |L.trace A h p - L.main p| ≤ C * (min 1 (4/‖p‖) * h)^(2*k) := by
  obtain ⟨C,hC,h₀⟩ := L.outer_sum A k
  refine ⟨C,hC,fun p hp h hh => L.deviation A _ _ fun I hI => ?_⟩
  have he (i) (hi : i ∈ I) : i ∈ cut A h :=
    by simpa [Forbidden,show ¬‖p‖ ≤ 1 by linarith] using hI i hi
  have hn : 0 < ‖p‖ := by linarith
  rcases le_total ‖p‖ 4 with hp'|hp'
  · rw [min_eq_left ((one_le_div hn).mpr hp'),one_mul]
    exact h₀ p ⟨hp,hp'⟩ h hh I he
  let a := 4/‖p‖
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ 1 := (div_le_one hn).mpr hp'
  have ht : a*h ∈ Ioc (0:ℝ) 1 := ⟨mul_pos ha hh.1,
    (mul_le_of_le_one_left hh.1.le hl).trans hh.2⟩
  rw [min_eq_right hl]
  simp_rw [L.dilation A hp' h]
  refine h₀ _ ?_ _ ht I ?_
  · change ‖a • p‖ ∈ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,show a * ‖p‖ = 4 from div_mul_cancel₀ _ hn.ne']
    norm_num
  intro i hi
  rw [in_cut A ht.1]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le
    (mul_le_of_le_one_left hh.1.le hl) 2) (PacketTrace.nonnegative A i)).trans
      ((in_cut A hh.1 i).mp (he i hi))

end Bundle

end Corner.BandLeak
