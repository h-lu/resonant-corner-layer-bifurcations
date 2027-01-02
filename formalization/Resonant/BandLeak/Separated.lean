module
public import Resonant.BandLeak.Projection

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

def Gap (den : PacketBand.Args (E m) N → ℝ) (p : E m) (h M : ℝ) (i : ℕ) :=
  ∃ r, Separates A L.phase L.J den p h M i r

theorem separated (hk : IsCompact K) (hd : Divide B K L.J den) (k : ℕ) :
    ∃ C > 0, ∀ p ∈ K, ∀ h ∈ Ioc (0:ℝ) 1, ∀ M, ∀ I : Finset ℕ,
      (∀ i ∈ I, L.Gap A den p h M i) →
        ∑ i ∈ I, L.intensity A h p i ≤ C*(M*h)^(2*k) := by
  obtain ⟨C,hC,h₀⟩ := PacketBand.iterate A hk L.closed (L.reg K) hd (L.good K) k
  refine ⟨2*C,by positivity,fun p hp h hh M I hI => ?_⟩
  unfold Gap at hI
  choose! r hr using hI
  have he θ : ∑ i ∈ I, coeff A i (L.wave p h θ)^2 ≤ C*(M*h)^(2*k) :=
    h₀ p hp h hh θ M I r hr
  simp only [intensity,Finset.sum_add_distrib]
  linarith only [he 0,he (-(π/2))]

lemma inner_bound :
    ∃ C > 0, ∀ p : E m, ‖p‖ ≤ 1/2 → ∀ h ∈ Ioc (0:ℝ) 1,
      |L.trace A h p - L.main p| ≤ C*h^2 := by
  let f (z : PacketBand.Args (E m) N) := 1 - z.1.2 * L.symbol (z.1.1,z.2)
  have hd : Divide B (closedBall 0 (1/2)) L.J f := by
    intro z hz
    have hp : ‖z.1.1‖ ≤ 1/2 := by simpa using hz.1.1
    have hs := L.sym_reg s z.1.1 hz.2.1
    refine ⟨contDiffAt_const.sub (contDiffAt_fst.snd.mul
      (hs.comp (f := fun w : PacketBand.Args (E m) N => (w.1.1,w.2)) z
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))),?_⟩
    have ht : L.symbol (z.1.1,z.2) ≤ 1/2 := L.inner _ hp _ hz.2
    have he := mul_le_mul_of_nonneg_left ht hz.1.2.1
    unfold f
    linarith [hz.1.2.2]
  obtain ⟨C,hC,h₀⟩ := L.separated A (isCompact_closedBall ..) hd 1
  refine ⟨C,hC,fun p hp h hh => L.deviation A _ _ fun I hI => ?_⟩
  rw [show C*h^2 = C*(1*h)^(2*1) by ring]
  refine h₀ p (by simpa using hp) h hh 1 I fun i hi => ?_
  have hq : i ∉ cut A h := by simpa [Forbidden,show ‖p‖ ≤ 1 by linarith] using hI _ hi
  rw [in_cut A hh.1,not_le] at hq
  let e := h^2*A.val i
  have he : 0 < e := zero_lt_one.trans hq
  have ht := inv_le_one_of_one_le₀ hq.le
  refine ⟨e⁻¹,⟨(inv_pos.mpr he).le,ht⟩,-e⁻¹,by rw [abs_neg,abs_of_pos (inv_pos.mpr he)]; exact ht,?_⟩
  intro y _
  change 1 - e⁻¹ * L.symbol (p,y) = -e⁻¹ * (L.symbol (p,y) - e)
  field_simp
  ring

end Bundle

end Corner.BandLeak
