module
public import Resonant.FibreMultiplier.Control
public import Resonant.FibreModel.Cubic
public import Resonant.CenterBlocks.Tests
public import Resonant.CenterBlocks.PlaneSource
public import Resonant.CenterBlocks.PlaneInverse

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.CenterBlocks.Tests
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

lemma axial_test (P : Packets.System v M h) (he : MFrame v M h A e)
    (hy : AxialModelInverseSquare v M h e x y) (hm : Centers.admissible (M i) m)
    (hf : rapidWave f) (hp : ∀ j, bracket (e j i m) f = 0) :
    cylinderForm v (M i) h m f (y i m) =
      bracket f (axial_packetSquare M h (packetSum e x) i m) := by
  let z := axial_packetSquare M h (packetSum e x)
  have hz : RealPacket M z := axial_square_real P.valid (combination he.2.1 x)
  have hr := (P.bound i).data P.matchProfile m
  have hw (α : ℂ) := real (smul_rapid hf α) hm
  have ht (α : ℂ) : MPerp e (pair i m (α • f)) := by
    intro j
    rw [mass (he.2.1 j) (smul_rapid hf α),Quartic.bracket_mul (rapid (he.2.1 j) i m) hf,
      hp,mul_zero,Complex.zero_re,mul_zero]
  have hv (α : ℂ) : (α * cylinderForm v (M i) h m (y i m) f).re =
      (α * bracket (z i m) f).re := by
    have h' : packetForm v M h (pair i m (α • f)) y = packetPair (pair i m (α • f)) z :=
      hy.2.2 _ (hw α) (ht α)
    rw [form_swap P (hw α) hy.1,pair_symm (hw α) hz P.S,form P hy.1 (smul_rapid hf α),
      mass hz (smul_rapid hf α),Quartic.form_mul hr (rapid hy.1 i m) hf,
      Quartic.bracket_mul (rapid hz i m) hf] at h'
    exact mul_left_cancel₀ two_ne_zero h'
  have he' : cylinderForm v (M i) h m (y i m) f = bracket (z i m) f := by
    apply Complex.ext
    · simpa using hv 1
    · simpa using hv Complex.I
  rw [← Quartic.form_conj hr (rapid hy.1 i m) hf,he',Quartic.bracket_conj (rapid hz i m) hf]
end Corner.CenterBlocks

-- Fibre-weighted version of Resonant.CenterBlocks.PlaneSource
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

def axial_planeSquare (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :=
  axial_packetSquare (single D) h (one (0:Fin 1) ξ α)

lemma axial_at_zero (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :
    axial_planeSquare D h ξ α 0 0 = Quartic.axial_forcing D h ξ α := by
  funext z x
  rw [axial_planeSquare,axial_packetSquare,tsum_eq_single (0:ℤ)]
  · rw [sub_zero,one_eq]
    simp only [Quartic.axial_forcing,axial_sourceW,sq]
  intro b hb
  have he : one (0:Fin 1) ξ α 0 b = 0 :=
    away (i := (0:Fin 1)) (j := 0) (f := α • ξ) (by omega)
  rw [he,Pi.zero_apply,Pi.zero_apply,zero_mul]

lemma axial_outside (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) (hd : d ≠ 0) :
    axial_planeSquare D h ξ α 0 d = 0 := by
  have he (l : ℤ) (hl : l ≠ 0) : one (0:Fin 1) ξ α 0 l = 0 :=
    away (i := (0:Fin 1)) (j := 0) (f := α • ξ) (by omega)
  funext z x
  rw [axial_planeSquare,axial_packetSquare,tsum_eq_single (0:ℤ)]
  · simp [he d hd]
  intro b hb
  simp [he b hb]

lemma axial_pair_zero (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) (V : Packet 1) :
    packetPair (axial_planeSquare D h ξ α) V = (bracket (Quartic.axial_forcing D h ξ α) (V 0 0)).re := by
  rw [packetPair,Fin.sum_univ_one,tsum_eq_single (0:ℤ),axial_at_zero]
  intro b hb
  simp [axial_outside D h ξ α hb,bracket,cylInt]

lemma axial_cubic (D : Cylinder) (h : ℝ) (ξ : Wave) (α : ℂ) :
    packetPair (axial_planeSquare D h ξ α) (one (0:Fin 1) ξ α) =
      (bracket (Quartic.axial_forcing D h ξ α) (Quartic.realWave ξ α)).re := by
  rw [axial_pair_zero,one_eq]
end Corner.CenterBlocks

-- Fibre-weighted version of Resonant.CenterBlocks.PlaneInverse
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

lemma axial_restricted (hx : packetSum T x = one (0:Fin 1) (ψ h n 0) α)
    (hy : AxialModelInverseSquare v (single D) h T x W) :
    Quartic.Restricted v D h 0 (ψ h n 0) (Quartic.axial_forcing D h (ψ h n 0) α) (W 0 0) := by
  obtain ⟨P⟩ := R.system
  have hf := R.cc.frame.1
  have hm : Centers.admissible (single D 0) 0 := Or.inr rfl
  refine ⟨⟨rapid hy.1 _ _,?_,?_⟩,?_⟩
  · exact ortho P he hy.1 hy.2.1 hf hm (fun a => R.member ⟨a,0,by simp⟩)
  · exact ortho P he hy.1 hy.2.1 (star_rapid hf) hm (fun a => R.member ⟨0,a,by simp⟩)
  intro f ht
  have h' := axial_test P he hy hm ht.1 (column_perp R he ht)
  rw [hx,Nat.cast_zero] at h'
  rw [← axial_at_zero D h (ψ h n 0) α]
  exact h'

theorem axial_plane_fourth (hx : packetSum T x = one (0:Fin 1) (ψ h n 0) α)
    (hj : AxialModelCoefficients v (single D) h T x J) :
    AxialOneQuartic v D h (ψ h n 0) α (2*J 4) := by
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  have hs := axial_restricted R he hx hY
  have hr := R.cc.value (Quartic.axial_force_rapid R.cc.valid R.cc.frame.1 α) hs
  refine Quartic.axial_one_iff.mpr ⟨Y 0 0,hs,?_⟩
  rw [hx] at hb
  change J 4 = -packetPair (axial_planeSquare D h (ψ h n 0) α) Y / 2 at hb
  rw [axial_pair_zero] at hb
  rw [show 2 * J 4 = -(bracket (Quartic.axial_forcing D h (ψ h n 0) α) (Y 0 0)).re by linarith,
    Complex.ofReal_neg,neg_neg]
  exact hr

theorem axial_plane_coefficients (hj : AxialModelCoefficients v (single D) h T x J) :
    ∃ α : ℂ, ‖x‖^2 = 2*‖α‖^2 ∧
      J 3 = (bracket (Quartic.axial_forcing D h (ψ h n 0) α) (Quartic.realWave (ψ h n 0) α)).re / 3 ∧
      AxialOneQuartic v D h (ψ h n 0) α (2*J 4) := by
  obtain ⟨α,hx,hn⟩ := plane R he x
  refine ⟨α,hn,?_,axial_plane_fourth R he hx hj⟩
  have hh := hj.2.2.2.1
  rw [hx] at hh
  exact hh.trans (congrArg (· / 3) (axial_cubic D h (ψ h n 0) α))
end Corner.CenterBlocks
