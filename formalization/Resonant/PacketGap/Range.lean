module
public import Resonant.PacketGap.Shift

@[expose] public noncomputable section
namespace Corner.PacketGap
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

variable {i : Fin r} {m : ℤ} {ξ η ζ : Packets.Coeff P.S r}

def Avoid (v : Normal) (M : Fin r → Cylinder) (h a : ℝ) (w : Packet r) :=
  ∀ u, MMode v M h a u → packetPair u w = 0

lemma avoid_of_perp (S : Scale) (hF : MFrame v M h A e) (ha : a ∈ A)
    (hw : RealPacket M w) (ho : MPerp e w) : Avoid v M h a w := by
  intro u hu
  obtain ⟨x,rfl⟩ := hF.2.2.2 _ ha _ hu
  rw [pair_sum hF.2.1 _ hw S]
  simp [show ∀ j, packetPair (e j) w = 0 from ho]

lemma annihilate (hw : RealPacket M w) (ha : Avoid v M h a w)
    (hr : RealCoeff M ξ) (he : P.Eigen a ξ) :
    dot ξ (metric P.S (fields P.S w)) = 0 := by
  by_cases hn : ξ = 0
  · rw [hn,dot_comm,dot_zero]
  obtain ⟨u,hu,rfl⟩ := he.synthesize hr
  rw [← expanded hu hw P.S]
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hn
    funext i m
    change encode P.S (waveJet 0) = 0
    rw [jet_zero,encoded_zero]
  have hs : PacketFrame.Solves v M h a u :=
    fun _ hy => P.full_eigen (embedded hu) (embedded hy) he
  obtain ⟨b,hb,hm⟩ := PacketFrame.normalize P hu hu0 hs
  have hn := ha _ hm
  rw [PacketFrame.pair_scale P.S hu b hw] at hn
  rw [(mul_eq_zero.mp hn).resolve_left hb.ne',mul_zero]

lemma preimage (P : Packets.System v M h) (hw : RealPacket M w) (ha : Avoid v M h a w) :
    ∃ η : Packets.Coeff P.S r, op P a η = metric P.S (fields P.S w) := by
  let y := metric P.S (fields P.S w)
  have hr := (conj_field P.S hw).metric
  have hs := (sparse_fields P.S hw).metric
  obtain ⟨η,hη,hf,he⟩ := split (P := P) a hr hs
  let z := y - op P a η
  have hz : Sparse z := he.sparse
  have ht := annihilate hw ha (hr.sub (real_shift (P := P) hη a)) he
  have hl : dot z z = 0 := by
    change dot z (y - op P a η) = 0
    rw [hz.dot_sub,symmetric (P := P) hz hf,zero_iff.mpr he,dot_zero,sub_zero]
    exact ht
  exact ⟨η,(sub_eq_zero.mp (hz.definite hl)).symm⟩

lemma orthogonal (hw : RealPacket M w) (ha : Avoid v M h a w)
    {u : graph P.S.A} (he : (P.mode i m).Eigen a u) :
    ⟪J P.S.A u, J P.S.A (fields P.S w i m)⟫_ℂ = 0 := by
  obtain ⟨η,hη⟩ := preimage P hw ha
  have hn : (shift (P.mode i m) a).T u = 0 := by
    rw [shift_apply,sub_eq_zero]
    exact he
  rw [← base_pair]
  change ⟪u,metric P.S (fields P.S w) i m⟫_ℂ = 0
  rw [← hη,at_mode,← (shift _ _).symm,hn,inner_zero_left]

end Corner.PacketGap
