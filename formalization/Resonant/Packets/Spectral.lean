module
public import Resonant.Packets.Full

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

namespace System

variable (P : System v M h) {ξ η : Coeff P.S r}

lemma cutoff (R : ℝ) : ∃ N : ℕ, ∀ a ≤ R, ∀ ξ, P.Eigen a ξ →
    ∀ i m, N < m.natAbs → ξ i m = 0 := by
  have hh : ∀ᶠ N : ℕ in atTop, ∀ i, (R + (P.bound i).shift + 1)/h < (N:ℝ) :=
    Filter.eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN⟩ := hh.exists
  refine ⟨N,fun a ha ξ he i m hm => ?_⟩
  by_contra hn
  have hh := (P.bound i).eigen_lower ((P.eigen_iff.mp he) i m) hn
  have hn' : (N:ℝ) < (m.natAbs:ℝ) := by exact_mod_cast hm
  have ht := (div_lt_iff₀ (P.valid i).hp).mp ((hN i).trans hn')
  nlinarith [sq_nonneg (h*(m.natAbs:ℝ)-1/2)]

lemma Eigen.rapid {P : System v M h} {ξ : Coeff P.S r} (he : P.Eigen a ξ) (i : Fin r) (m : ℤ) :
    Rapid (ξ i m) := (P.regular i m).eigen (P.eigen_iff.mp he i m)

lemma Eigen.sparse {P : System v M h} {ξ : Coeff P.S r} (he : P.Eigen a ξ) : Sparse ξ := by
  obtain ⟨N,hN⟩ := P.cutoff a
  exact fun i => finite_cut N (hN a le_rfl ξ he i)

lemma Eigen.synthesize {P : System v M h} {ξ : Coeff P.S r}
    (he : P.Eigen a ξ) (hr : RealCoeff M ξ) : ∃ u, RealPacket M u ∧ fields P.S u = ξ :=
  Packets.synthesize hr he.rapid he.sparse

lemma eigen_packet (hu : RealPacket M u) (he : P.Eigen a (fields P.S u))
    (hn : packetPair u u = 1) : MMode v M h a u :=
  ⟨hu,hn,fun _ hw => P.full_eigen (embedded hu) (embedded hw) he⟩

lemma full_to_eigen (hY : FullMode v M h a Y) : P.Eigen a (code P.S Y) :=
  P.test_eigen hY.1 fun _ hw => hY.2.2 _ (embedded hw)

include P in
theorem full_modes (R : ℝ) :
    ∃ N : ℕ, ∀ a ≤ R, ∀ Y, FullMode v M h a Y →
      ∃ u, MMode v M h a u ∧ SamePacket Y (packetJet u) ∧
        ∀ i m, N < m.natAbs → u i m = 0 := by
  obtain ⟨N,hN⟩ := P.cutoff R
  refine ⟨N,fun a ha Y hY => ?_⟩
  have he := P.full_to_eigen hY
  obtain ⟨u,hu,hu'⟩ := he.synthesize (real_code P.S hY.1)
  have hn : packetPair u u = 1 := by
    apply mul_left_cancel₀ positive.ne'
    rw [← pair_embed,full_pair P.S (embedded hu) (embedded hu)]
    change dot (fields P.S u) (metric P.S (fields P.S u)) = _
    rw [hu',← full_pair P.S hY.1 hY.1,hY.2.1]
  refine ⟨u,P.eigen_packet hu (hu'.symm ▸ he) hn,
    (same_packet hY.1 (embedded hu) P.S).mpr hu'.symm,fun i m hm => ?_⟩
  have hr := (coded P.S (embedded hu) i m).val
  unfold fields at hu'
  rw [hu',hN a ha _ he i m hm,map_zero] at hr
  exact rapid_ext (rapid hu i m) zero_rapid (hr.unique Rep.zero)

end System


end Corner.Packets
