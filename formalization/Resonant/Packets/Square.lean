module
public import Resonant.Packets.Convolution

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

open Function

def modes (u : ℤ → Wave) (z x t : ℝ) (m : ℤ) := phase (m*t) * u m z x

lemma modes_finite {u : ℤ → Wave} (hu : (support u).Finite) (z x t : ℝ) :
    (support (modes u z x t)).Finite := by
  refine hu.subset fun m hm => ?_
  intro he
  exact hm (by simp [modes,he])

lemma phase_star (t : ℝ) : phase (-t) = star (phase t) := by
  rw [phase,phase,Complex.star_def,← Complex.exp_conj]
  simp

lemma modes_real {u : ℤ → Wave} (he : ∀ m, u (-m) = conjugateWave (u m)) (z x t : ℝ) :
    ((∑' m, modes u z x t m).re:ℂ) = ∑' m, modes u z x t m := by
  have h : (∑' m, modes u z x t m) = star (∑' m, modes u z x t m) := by
    rw [tsum_star,← (Equiv.neg ℤ).tsum_eq]
    apply tsum_congr
    intro m
    change modes u z x t (-m) = _
    simp only [modes,Int.cast_neg,neg_mul,phase_star,he m,star_mul,conjugateWave]
    rw [mul_comm]
  apply Complex.ext
  · rfl
  have hi := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  linarith

lemma modes_square (M : Fin r → Cylinder) (u : Packet r) (i : Fin r) (h z x t : ℝ) (m : ℤ) :
    modes (packetSquare M h u i) z x t m = (multiplier (M i) h z x : ℂ) *
      (∑' j : ℤ, modes (u i) z x t j * modes (u i) z x t (m-j)) := by
  rw [modes,packetSquare,mul_left_comm,← tsum_mul_left (a := phase _)]
  apply congrArg (_ * ·)
  apply tsum_congr
  intro j
  have he : phase (m*t) = phase (j*t) * phase ((↑(m-j):ℝ)*t) := by
    rw [← Orbit.phase_add,Int.cast_sub]
    congr 1
    ring
  rw [he,modes,modes]
  ring

theorem evaluate_square (hu : RealPacket M u) (i : Fin r) (h z x t : ℝ) :
    evaluatePacket (packetSquare M h u) i z x t =
      multiplier (M i) h z x * (evaluatePacket u i z x t)^2 := by
  have hr : (evaluatePacket u i z x t : ℂ) = ∑' m, modes (u i) z x t m :=
    modes_real (fun m => ((hu i).2 m).2.1) _ _ _
  change (∑' m, modes (packetSquare M h u i) z x t m).re = _
  simp_rw [modes_square]
  rw [tsum_mul_left,cauchy (modes_finite (hu i).1 z x t),← hr,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re]

lemma square_zero (M : Fin r → Cylinder) (u : Packet r) (h : ℝ) (i : Fin r) (m : ℤ)
    (he : convolution (u i) m = 0) : packetSquare M h u i m = 0 := by
  funext z x
  change (multiplier (M i) h z x : ℂ) * convolution (u i) m z x = 0
  rw [he]
  simp

lemma square_real (hd : ∀ i, Strip.Valid (M i) h) (hu : RealPacket M u) :
    RealPacket M (packetSquare M h u) := by
  intro i
  refine ⟨(convolution_support (hu i).1).subset
    (fun m hm he => hm (square_zero M u h i m he)),fun m => ⟨?_,?_,?_⟩⟩
  · exact (hd i).mult_rapid (convolution_rapid (hu i).1 (fun j => ((hu i).2 j).1) m)
  · funext z x
    change (multiplier (M i) h z x:ℂ) * convolution (u i) (-m) z x =
      star ((multiplier (M i) h z x:ℂ) * convolution (u i) m z x)
    rw [convolution_conj (fun j => ((hu i).2 j).2.1),star_mul,mul_comm,
      Complex.star_def,Complex.conj_ofReal]
    rfl
  · intro hp hm
    apply square_zero
    apply convolution_zero
    intro j
    by_cases hj : j = 0
    · right
      rw [hj,sub_zero]
      exact ((hu i).2 _).2.2 hp hm
    exact Or.inl (((hu i).2 _).2.2 hp hj)


end Corner.Packets
