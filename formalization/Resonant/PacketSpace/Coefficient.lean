module
public import Resonant.PacketSpace.Count
public import Resonant.MeanWindow.Isolated

@[expose] public noncomputable section
namespace Corner.PacketSpace
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame
variable {i : Fin r} {m : ℤ} {f g : Wave} {α : ℂ}

lemma component (P : Packets.System v M h) (hu : MMode v M h a u) (hn : u i m ≠ 0) :
    ∃ f, CMode v (M i) h m.natAbs a f ∧ ∃ c : ℂ, u i m = c • f := by
  let q := fields P.S u i m
  have he : (P.mode i m).Eigen a q :=
    P.eigen_iff.mp (P.test_eigen (embedded hu.1) hu.2.2) i m
  have hr : Rep (J P.S.A q) (u i m) := (coded P.S (embedded hu.1) i m).val
  have hq : q ≠ 0 := by
    intro hq
    rw [hq,map_zero] at hr
    exact hn (rapid_ext (rapid hu.1 i m) zero_rapid (hr.unique Rep.zero))
  let D := (P.bound i).data P.matchProfile m.natAbs
  obtain ⟨f,hf,ht⟩ := D.of_nonzero (P.regular i m) he hq
  let c : ℂ := ↑(Real.sqrt period / ‖J P.S.A q‖)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (Real.sqrt_pos.mpr Meridian.positive) (Meridian.norm_pos (S := P.S) hq)).ne'
  have hf' : Rep (J P.S.A (c • q)) f := ht.val
  rw [map_smul] at hf'
  have hh := rapid_ext hf.1 (smul_rapid (rapid hu.1 i m) c) (hf'.unique (hr.smul c))
  exact ⟨f,hf,c⁻¹,by rw [hh,inv_smul_smul₀ hc]⟩

lemma index (hu : RealPacket M u) (hn : u i m ≠ 0) :
    Centers.admissible (M i) m.natAbs := by
  by_cases ht : (M i).toroidal = true
  · exact .inl ht
  have he : m = 0 := by_contra fun he =>
    hn (on_plane hu (Bool.eq_false_iff.mpr ht) he)
  exact .inr (by rw [he,Int.natAbs_zero])

lemma hit (P : Packets.System v M h) (hu : MMode v M h a u) :
    ∃ i m, u i m ≠ 0 ∧ Centers.admissible (M i) m.natAbs ∧ ∃ f, CMode v (M i) h m.natAbs a f := by
  have he : ∃ i m, u i m ≠ 0 := by
    by_contra! he
    have ht := hu.2.1
    simp [packetPair,he,bracket] at ht
  obtain ⟨i,m,hn⟩ := he
  obtain ⟨f,hf,_⟩ := component P hu hn
  exact ⟨i,m,hn,index hu.1 hn,f,hf⟩

end Corner.PacketSpace
