module
public import Resonant.CenterBlocks.PlaneSource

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

variable (R : CenterRank.Selected v D L ψ h n 0 A) (he : MFrame v (single D) h A T)
include R he

lemma column_perp (hf : Quartic.Perp (ψ h n 0) (star (ψ h n 0)) f) (j : Fin k) :
    bracket (T j 0 0) f = 0 := by
  obtain ⟨P⟩ := R.system
  have hb := column P he j
  rw [R.one_eq] at hb
  obtain ⟨α,hh⟩ := hb
  have hu := R.cc.frame.1
  have hw := star_rapid hu
  rw [(Quartic.perp_iff (rapid (he.2.1 j) 0 0) hf.1),← hh,one_value,
    Quartic.combine hf.1 hu hw,(Quartic.perp_iff hf.1 hu).mpr hf.2.1,
    (Quartic.perp_iff hf.1 hw).mpr hf.2.2]
  simp

lemma restricted (hx : packetSum T x = one (0:Fin 1) (ψ h n 0) α)
    (hy : ModelInverseSquare v (single D) h T x W) :
    Quartic.Restricted v D h 0 (ψ h n 0) (Quartic.forcing D h (ψ h n 0) α) (W 0 0) := by
  obtain ⟨P⟩ := R.system
  have hf := R.cc.frame.1
  have hm : Centers.admissible (single D 0) 0 := Or.inr rfl
  refine ⟨⟨rapid hy.1 _ _,?_,?_⟩,?_⟩
  · exact ortho P he hy.1 hy.2.1 hf hm (fun a => R.member ⟨a,0,by simp⟩)
  · exact ortho P he hy.1 hy.2.1 (star_rapid hf) hm (fun a => R.member ⟨0,a,by simp⟩)
  intro f ht
  have h' := test P he hy hm ht.1 (column_perp R he ht)
  rw [hx,Nat.cast_zero] at h'
  rw [← at_zero D h (ψ h n 0) α]
  exact h'

theorem plane_fourth (hx : packetSum T x = one (0:Fin 1) (ψ h n 0) α)
    (hj : ModelCoefficients v (single D) h T x J) :
    OneQuartic v D h (ψ h n 0) α (2*J 4) := by
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  have hs := restricted R he hx hY
  have hr := R.cc.value (Quartic.force_rapid R.cc.valid R.cc.frame.1 α) hs
  refine Quartic.one_iff.mpr ⟨Y 0 0,hs,?_⟩
  rw [hx] at hb
  change J 4 = -packetPair (planeSquare D h (ψ h n 0) α) Y / 2 at hb
  rw [pair_zero] at hb
  rw [show 2 * J 4 = -(bracket (Quartic.forcing D h (ψ h n 0) α) (Y 0 0)).re by linarith,
    Complex.ofReal_neg,neg_neg]
  exact hr

theorem plane_coefficients (hj : ModelCoefficients v (single D) h T x J) :
    ∃ α : ℂ, ‖x‖^2 = 2*‖α‖^2 ∧
      J 3 = (bracket (Quartic.forcing D h (ψ h n 0) α) (Quartic.realWave (ψ h n 0) α)).re / 3 ∧
      OneQuartic v D h (ψ h n 0) α (2*J 4) := by
  obtain ⟨α,hx,hn⟩ := plane R he x
  refine ⟨α,hn,?_,plane_fourth R he hx hj⟩
  have hh := hj.2.2.2.1
  rw [hx] at hh
  exact hh.trans (congrArg (· / 3) (cubic D h (ψ h n 0) α))

end Corner.CenterBlocks
