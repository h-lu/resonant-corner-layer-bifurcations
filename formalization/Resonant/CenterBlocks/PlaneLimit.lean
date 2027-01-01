module
public import Resonant.CenterBlocks.PlaneInverse

@[expose] public noncomputable section
namespace Corner.CenterBlocks
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame
variable {i : Fin r} {m : ℕ} {d : ℤ} {j : Fin r} {f g : Wave} {α : ℂ}
variable {ξ ζ u₀ w₀ : Wave} {β : ℂ}
variable {D : Cylinder} {p q : ℕ}
variable {L : Levels} {ψ : Traveling} {c : ℝ}
open HarmonicBlock
variable {V W : Packet 1} {T : Fin k → Packet 1}

open CenterRank
variable {J : ℕ → ℝ} {F : E k → E k}

lemma formula {Q : ℝ} (he : ‖x‖^2 = 2*‖α‖^2) (hb : |2*Q - b*‖α‖^4| ≤ a*‖α‖^4) :
    |Q - b/8 * ‖x‖^4| ≤ a/8 * ‖x‖^4 := by
  have hx : ‖x‖^4 = 4 * ‖α‖^4 := by rw [show 4 = 2 * 2 by rfl,pow_mul,he]; ring
  rw [hx,abs_le]
  constructor <;> linarith [abs_le.mp hb]

lemma plane_limit (hv : Calibrated v) (hm : ModelSmooth D) (hw : Waves v D L ψ)
    (hs : MeanWindow.Separate v D) (ho : OnePair v D L ψ) :
    ∃ b > 0, ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, MeanWindow.Center D L h n 0 →
      ∀ {k} {T : Fin k → Packet 1}, MFrame v (single D) h (box h) T →
      ∀ x : E k, ∀ J, ModelCoefficients v (single D) h T x J →
        |J 4 - b*‖x‖^4| ≤ ε*‖x‖^4 := by
  obtain ⟨b,⟨_,_,_,_,_,hb⟩,hq⟩ := ho
  refine ⟨b/8,by positivity,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,he⟩ := hq (ε*8) (by positivity)
  filter_upwards [he,Azimuth.small.eventually (gt_mem_nhds hδ),
    MeanWindow.centered hv hm hw 2,CenterRank.selected hv hm hw hs] with h hh ht hc hp n hn k T hT x J hJ
  have hi := hp n 0 hn
  have hpos := hi.cc.valid.hp
  have hn' : 0 < n := by
    have hx := (Real.rpow_pos_of_pos hpos (-1/3)).trans_le hn.2.1
    exact_mod_cast hx
  have hδ' (σ) := ((hc _ _ hn).2 σ).trans (show h^2 ≤ δ*h by nlinarith)
  obtain ⟨α,hx,_,hu⟩ := plane_coefficients hi hT hJ
  obtain ⟨Q,hQ,hb⟩ := hh n hn' hδ' α
  rw [(hi.cc.one α).unique hQ hu] at hb
  simpa only [mul_div_cancel_right₀ ε (by norm_num : (8:ℝ) ≠ 0)] using formula hx hb

end Corner.CenterBlocks
