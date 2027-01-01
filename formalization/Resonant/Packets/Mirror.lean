module
public import Resonant.Packets.Series

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

def conjJet (U : WaveJet) : WaveJet := ⟨star U.val,star U.z,star U.x⟩

lemma cyl_star (f : Wave) : cylInt (star f) = conj (cylInt f) := by
  simp only [cylInt,intervalIntegral.integral_of_le positive.le,Pi.star_apply,
    Complex.star_def,integral_conj,map_div₀,Complex.conj_ofReal]

lemma bracket_star (f g : Wave) : bracket (star f) (star g) = conj (bracket f g) := by
  change cylInt (Meridian.prod _ _) = conj (cylInt (Meridian.prod f g))
  rw [← cyl_star]
  apply congrArg cylInt
  funext z x
  simp only [Meridian.prod,Pi.star_apply,Complex.star_def,map_mul]

lemma waveNorm_star (f : Wave) : waveNorm (star f) = waveNorm f := by
  rw [waveNorm,bracket_star,Complex.conj_re]
  rfl

lemma conj_z (hf : rapidWave f) : dz (star f) = star (dz f) := by
  funext z x
  exact (has_dz hf z x).star.deriv

lemma conj_x (hf : rapidWave f) : dx (star f) = star (dx f) := by
  funext z x
  exact (has_dx hf z x).star.deriv

lemma conj_wave (hf : rapidWave f) : waveJet (star f) = conjJet (waveJet f) := by
  rw [waveJet,conj_z hf,conj_x hf]
  rfl

lemma conj_domain (hU : WaveDomain U) : WaveDomain (conjJet U) := by
  have he : confine (star U.val) = star (confine U.val) := by
    funext z x
    simp only [Pi.star_apply,confine,Complex.star_def,map_mul,Complex.conj_ofReal]
  have hc : WaveL2 (confine (star U.val)) := by rw [he]; exact hU.2.2.2.1.star
  refine ⟨hU.1.star,hU.2.1.star,hU.2.2.1.star,hc,fun f hf => ?_⟩
  obtain ⟨hz,hx⟩ := hU.2.2.2.2 _ (star_rapid hf)
  rw [conj_z hf] at hz
  rw [conj_x hf] at hx
  have ha := congrArg (starRingEnd ℂ) hz
  have hb := congrArg (starRingEnd ℂ) hx
  simp only [map_add,map_zero,← bracket_star,star_star] at ha hb
  exact ⟨ha,hb⟩

lemma real_deriv {F : ℝ → ℂ} (h : ∀ t, conj (F t) = F t) (t : ℝ) :
    conj (deriv F t) = deriv F t := by
  by_cases hd : DifferentiableAt ℝ F t
  · have he : star F = F := funext h
    have hh : deriv (star F) t = conj (deriv F t) := hd.hasDerivAt.star.deriv
    rw [he] at hh
    exact hh.symm
  rw [deriv_zero_of_not_differentiableAt hd,map_zero]

lemma real_log_z (D : Cylinder) (h z x : ℝ) : conj (dz (logU D h) z x) = dz (logU D h) z x :=
  real_deriv (F := fun t => logU D h t x) (fun _ => Complex.conj_ofReal _) _

lemma real_log_x (D : Cylinder) (h z x : ℝ) : conj (dx (logU D h) z x) = dx (logU D h) z x :=
  real_deriv (F := logU D h z) (fun _ => Complex.conj_ofReal _) _

lemma raw_star (v : Normal) (D : Cylinder) (h : ℝ) (n : ℕ) (U W : WaveJet) :
    Strip.raw v D h n (conjJet U) (conjJet W) = star (Strip.raw v D h n U W) := by
  funext z x
  simp only [Strip.raw,conjJet,jetNormal,jetTangent,sesq,Pi.star_apply,Complex.star_def,
    fixedR,map_mul,map_add,map_sub,Complex.conj_ofReal,real_log_z,real_log_x]

lemma form_star (v : Normal) (D : Cylinder) (h : ℝ) (n : ℕ) (U W : WaveJet) :
    jetForm v D h n (conjJet U) (conjJet W) = conj (jetForm v D h n U W) := by
  rw [Strip.jetForm_raw,Strip.jetForm_raw,raw_star,cyl_star]


end Corner.Packets
