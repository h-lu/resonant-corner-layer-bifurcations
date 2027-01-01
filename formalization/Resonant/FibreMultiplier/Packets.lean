module
public import Resonant.FibreMultiplier.Bounds
public import Resonant.FibreMultiplier.Definitions
public import Resonant.Packets.Square
public import Resonant.Packets.Weak

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.Packets.Square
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
open Function

lemma axial_modes_square (M : Fin r → Cylinder) (u : Packet r) (i : Fin r) (h z x t : ℝ) (m : ℤ) :
    modes (axial_packetSquare M h u i) z x t m = (FibreMultiplier.value (M i) h z x : ℂ) *
      (∑' j : ℤ, modes (u i) z x t j * modes (u i) z x t (m-j)) := by
  rw [modes,axial_packetSquare,mul_left_comm,← tsum_mul_left (a := phase _)]
  apply congrArg (_ * ·)
  apply tsum_congr
  intro j
  have he : phase (m*t) = phase (j*t) * phase ((↑(m-j):ℝ)*t) := by
    rw [← Orbit.phase_add,Int.cast_sub]
    congr 1
    ring
  rw [he,modes,modes]
  ring

theorem axial_evaluate_square (hu : RealPacket M u) (i : Fin r) (h z x t : ℝ) :
    evaluatePacket (axial_packetSquare M h u) i z x t =
      FibreMultiplier.value (M i) h z x * (evaluatePacket u i z x t)^2 := by
  have hr : (evaluatePacket u i z x t : ℂ) = ∑' m, modes (u i) z x t m :=
    modes_real (fun m => ((hu i).2 m).2.1) _ _ _
  change (∑' m, modes (axial_packetSquare M h u i) z x t m).re = _
  simp_rw [axial_modes_square]
  rw [tsum_mul_left,cauchy (modes_finite (hu i).1 z x t),← hr,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]

lemma axial_square_zero (M : Fin r → Cylinder) (u : Packet r) (h : ℝ) (i : Fin r) (m : ℤ)
    (he : convolution (u i) m = 0) : axial_packetSquare M h u i m = 0 := by
  funext z x
  change (FibreMultiplier.value (M i) h z x : ℂ) * convolution (u i) m z x = 0
  rw [he]
  simp

lemma axial_square_real (hd : ∀ i, Strip.Valid (M i) h) (hu : RealPacket M u) :
    RealPacket M (axial_packetSquare M h u) := by
  intro i
  refine ⟨(convolution_support (hu i).1).subset
    (fun m hm he => hm (axial_square_zero M u h i m he)),fun m => ⟨?_,?_,?_⟩⟩
  · exact (hd i).axial_mult_rapid (convolution_rapid (hu i).1 (fun j => ((hu i).2 j).1) m)
  · funext z x
    change (FibreMultiplier.value (M i) h z x:ℂ) * convolution (u i) (-m) z x =
      star ((FibreMultiplier.value (M i) h z x:ℂ) * convolution (u i) m z x)
    rw [convolution_conj (fun j => ((hu i).2 j).2.1),star_mul,mul_comm,
      Complex.star_def,Complex.conj_ofReal]
    rfl
  · intro hp hm
    apply axial_square_zero
    apply convolution_zero
    intro j
    by_cases hj : j = 0
    · right
      rw [hj,sub_zero]
      exact ((hu i).2 _).2.2 hp hm
    exact Or.inl (((hu i).2 _).2.2 hp hj)
end Corner.Packets

-- Fibre-weighted version of Resonant.Packets.Weak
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
variable {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}
variable {A : Set ℝ} {x₀ x₁ : E k}
variable {F : Packet r}

lemma axial_weak_model (hu : AxialModelInverseSquare v M h e x₀ u) :
    Weak v M h e (axial_packetSquare M h (packetSum e x₀)) (packetJet u) :=
  ⟨embedded hu.1,hu.2.1,hu.2.2⟩

lemma axial_weak_full (hu : AxialFullInverseSquare v M h e x₀ Y) :
    Weak v M h e (axial_packetSquare M h (packetSum e x₀)) Y :=
  ⟨hu.1.1,hu.1.2,fun _ hw hp => hu.2 _ ⟨embedded hw,hp⟩⟩
namespace System
variable (P : System v M h)
include P in

theorem axial_inverse (hF : MFrame v M h A e) (hc : CoversNull v M h A) (x : E k) :
    ∃ u, AxialModelInverseSquare v M h e x u ∧ AxialFullInverseSquare v M h e x (packetJet u) ∧
      (∀ w, AxialModelInverseSquare v M h e x w → w = u) ∧
      ∀ W, AxialFullInverseSquare v M h e x W → SamePacket W (packetJet u) := by
  have hf := axial_square_real P.valid (combination hF.2.1 x)
  obtain ⟨w,hw,he⟩ := P.solve_projected hF hc (project_real hF.2.1 hf) (project_perp hF hf P.S)
  have hu := project_real hF.2.1 hw
  have ho := project_perp hF hw P.S
  have hs : AxialFullInverseSquare v M h e x (packetJet (project e w)) :=
    ⟨⟨embedded hu,ho⟩,fun _ hW => P.solved hF hf hw he hW.1 hW.2⟩
  have hm : AxialModelInverseSquare v M h e x (project e w) :=
    ⟨hu,ho,fun _ hY hr => hs.2 _ ⟨embedded hY,hr⟩⟩
  refine ⟨_,hm,hs,fun u h => ?_,fun Y h => P.weak_unique hF hc hf (axial_weak_full h) (axial_weak_full hs)⟩
  exact field_injective h.1 hu P.S ((same_packet (embedded h.1) (embedded hu) P.S).mp
    (P.weak_unique hF hc hf (axial_weak_model h) (axial_weak_model hm)))
end System
end Corner.Packets
