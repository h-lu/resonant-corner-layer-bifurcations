module
public import Resonant.FibreModel.PlaneTerms
public import Resonant.CenterBlocks.Split
public import Resonant.CenterBlocks.Three
public import Resonant.CenterBlocks.Inverse
public import Resonant.CenterBlocks.Torus

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.CenterBlocks.Split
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

lemma axial_sum_square (D : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (d : ℤ) (z x : ℝ) :
    axial_packetSquare (single D) h (pair (0:Fin 1) m f) 0 d z x =
      (FibreMultiplier.value D h z x : ℂ) * (f z x * pair (0:Fin 1) m f 0 (d-m) z x +
        star (f z x) * pair (0:Fin 1) m f 0 (d-(-(m:ℤ))) z x) := by
  unfold axial_packetSquare
  rw [block_sum 0 m f (fun j g => g z x * pair (0:Fin 1) m f 0 (d-j) z x)
    (by simp) (by simp [add_mul])]
  rfl

lemma axial_selfK (D : Cylinder) (h : ℝ) (f : Wave) :
    star (axial_sourceK D h f) = axial_sourceK D h f := by
  funext z x
  simp only [Pi.star_apply,axial_sourceK,star_mul,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

lemma axial_split (D : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :
    axial_packetSquare (single D) h (pair (0:Fin 1) m f) =
      pair 0 0 (axial_sourceK D h f) + pair 0 (2*m) (axial_sourceW D h f) := by
  funext j d z x
  rw [Subsingleton.elim j 0,axial_sum_square]
  simp only [Pi.add_apply,eval,ite_true,Nat.cast_zero,neg_zero,axial_selfK,Nat.cast_mul,Nat.cast_ofNat]
  have h₁ : d - m = (m:ℤ) ↔ d = 2*m := by omega
  have h₂ : d - m = -(m:ℤ) ↔ d = 0 := by omega
  have h₃ : d - -(m:ℤ) = (m:ℤ) ↔ d = 0 := by omega
  have h₄ : d - -(m:ℤ) = -(m:ℤ) ↔ d = -(2*m) := by omega
  simp only [h₁,h₂,h₃,h₄]
  split_ifs <;> simp [axial_sourceK,axial_sourceW,star_mul,sq] <;> ring
end Corner.CenterBlocks

-- Fibre-weighted version of Resonant.CenterBlocks.Three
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

lemma axial_factor_zero (hm : 0 < m) (D : Cylinder) (h : ℝ) (f : Wave) :
    axial_packetSquare (single D) h (pair (0:Fin 1) m f) 0 0 =
      axial_sourceK D h f + axial_sourceK D h f := by
  rw [axial_split,Pi.add_apply,Pi.add_apply,HarmonicBlock.base,axial_selfK,away (m := 2*m) (by omega : (0:ℤ).natAbs ≠ 2*m),
    add_zero]

lemma axial_factor_twice (hm : 0 < m) (D : Cylinder) (h : ℝ) (f : Wave) :
    axial_packetSquare (single D) h (pair (0:Fin 1) m f) 0 (2*m:ℕ) = axial_sourceW D h f := by
  rw [axial_split,Pi.add_apply,Pi.add_apply,away (m := 0) (by omega : ((2*m:ℕ):ℤ).natAbs ≠ 0),
    zero_add,pos (by omega : 0 < 2*m)]

lemma axial_cubic_zero (hm : 0 < m) (hd : Strip.Valid D h) (ht : D.toroidal = true)
    (hf : rapidWave f) :
    packetPair (axial_packetSquare (single D) h (pair (0:Fin 1) m f)) (pair 0 m f) = 0 := by
  have hr := axial_square_real (M := single D) (fun _ => hd)
    (real (i := (0:Fin 1)) (m := m) hf (Or.inl ht))
  rw [mass hr hf,axial_split,Pi.add_apply,Pi.add_apply,
    away (m := 0) (by omega : (m:ℤ).natAbs ≠ 0),
    away (m := 2*m) (by omega : (m:ℤ).natAbs ≠ 2*m),add_zero]
  simp [bracket,cylInt]

lemma axial_pair_three (S : Scale) (hd : Strip.Valid D h) (ht : D.toroidal = true)
    (hf : rapidWave f) (hV : RealPacket (single D) V) (m : ℕ) :
    packetPair (axial_packetSquare (single D) h (pair (0:Fin 1) m f)) V =
      2*(bracket (V 0 0) (axial_sourceK D h f)).re +
      2*(bracket (V 0 (2*m:ℕ)) (axial_sourceW D h f)).re := by
  obtain ⟨hk,hw⟩ := Quartic.axial_sources hd hf
  have h₁ : RealPacket (single D) (pair (0:Fin 1) 0 (axial_sourceK D h f)) := real hk (Or.inr rfl)
  have h₂ : RealPacket (single D) (pair (0:Fin 1) (2*m) (axial_sourceW D h f)) := real hw (Or.inl ht)
  rw [axial_split,pair_add S h₁ h₂ hV,pair_symm h₁ hV S,pair_symm h₂ hV S,mass hV hk,mass hV hw,
    Nat.cast_zero]
end Corner.CenterBlocks

-- Fibre-weighted version of Resonant.CenterBlocks.Inverse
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

lemma axial_component_inverse (P : Packets.System v M h) (he : MFrame v M h A e)
    (hy : AxialModelInverseSquare v M h e x y) (ha : Centers.admissible (M i) m)
    (ho : ∀ j, e j i m = 0) (hg : Quartic.Gap v (M i) h m) :
    CInverse v (M i) h m (axial_packetSquare M h (packetSum e x) i m) (y i m) := by
  have h₀ (f : Wave) (j : Fin k) : bracket (e j i m) f = 0 := by
    rw [ho]
    simp [bracket,cylInt]
  exact ⟨rapid hy.1 i m,fun f hf => axial_test P he hy ha hf (h₀ f),hg.regular⟩
variable (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T)
include R hm
include he

lemma axial_inverse (hy : AxialModelInverseSquare v (single D) h T x V)
    (j : ℕ) (hj : j ≠ m) :
    CInverse v (single D 0) h j (axial_packetSquare (single D) h (packetSum T x) 0 j) (V 0 j) := by
  obtain ⟨P⟩ := R.system
  have ha : Centers.admissible (single D 0) j := Or.inl (active R hm)
  have ho (i : Fin k) : T i 0 (j:ℤ) = 0 :=
    column_off R hm he i (j:ℤ) (by rw [Int.natAbs_natCast]; exact hj)
  exact axial_component_inverse (i := 0) (m := j) P he hy ha ho (R.other j ha hj)

lemma axial_source_inverses (hx : packetSum T x = pair 0 m f)
    (hy : AxialModelInverseSquare v (single D) h T x V) :
    CInverse v D h 0 (axial_sourceK D h f + axial_sourceK D h f) (V 0 0) ∧
    CInverse v D h (2*m) (axial_sourceW D h f) (V 0 (2*m:ℕ)) := by
  have h₁ := axial_inverse R hm he hy 0 (by omega)
  have h₂ := axial_inverse R hm he hy (2*m) (by omega)
  rw [hx,Nat.cast_zero,axial_factor_zero hm] at h₁
  rw [hx,axial_factor_twice hm] at h₂
  exact ⟨h₁,h₂⟩

lemma axial_torus_fourth (hf : rapidWave f) (hx : packetSum T x = pair 0 m f)
    (hj : AxialModelCoefficients v (single D) h T x J) :
    AxialRealQuartic v D h m f (2*J 4) := by
  obtain ⟨P⟩ := R.system
  obtain ⟨Y,hY,hb⟩ := hj.2.2.2.2
  obtain ⟨h₁,h₂⟩ := axial_source_inverses R hm he hx hY
  obtain ⟨hk,hw⟩ := Quartic.axial_sources R.cc.valid hf
  obtain ⟨a,ha,_⟩ := Quartic.pairing R.cc.calibrated R.cc.valid (allowed R hm).zero.regular hk
  have h₃ := double ((P.bound 0).data P.matchProfile 0) hk h₁ ha
  have h₄ := Quartic.real_value ((P.bound 0).data P.matchProfile (2*m)) hw h₂
  refine ⟨a,_,ha,⟨_,h₂,h₄⟩,?_⟩
  rw [hx,axial_pair_three P.S R.cc.valid (active R hm) hf hY.1,h₃,
    ← Quartic.bracket_conj hw h₂.1,Complex.conj_re] at hb
  linarith
end Corner.CenterBlocks

-- Fibre-weighted version of Resonant.CenterBlocks.Torus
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

theorem axial_torus_coefficients (R : CenterRank.Selected v D L ψ h n m A) (hm : 0 < m)
    (he : MFrame v (single D) h A T) (hj : AxialModelCoefficients v (single D) h T x J) :
    J 3 = 0 ∧ ∃ α β, packetSum T x = two (0:Fin 1) m (ψ h n m) (α,β) ∧
      ‖x‖^2 = 2*(‖α‖^2+‖β‖^2) ∧ AxialRealQuartic v D h m (twoWave (ψ h n m) α β) (2*J 4) := by
  obtain ⟨α,β,hx,hn⟩ := torus R hm he x
  have hh : packetSum T x = pair 0 m (twoWave (ψ h n m) α β) := hx
  have hf := Quartic.two R.cc.frame.1 α β
  refine ⟨?_,α,β,hx,hn,axial_torus_fourth R hm he hf hh hj⟩
  have hc := hj.2.2.2.1
  rw [hh,axial_cubic_zero hm R.cc.valid (active R hm) hf,zero_div] at hc
  exact hc
end Corner.CenterBlocks
