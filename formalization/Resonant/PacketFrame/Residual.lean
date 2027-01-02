module
public import Resonant.PacketFrame.Algebra

@[expose] public noncomputable section
namespace Corner.PacketFrame
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

def Solves (v : Normal) (M : Fin r → Cylinder) (h l : ℝ) (u : Packet r) :=
  ∀ w, RealPacket M w → packetForm v M h w u = l * packetPair w u

lemma orthogonal (P : Packets.System v M h) (hu : MMode v M h a u)
    (hw : MMode v M h b w) (hab : a ≠ b) : packetPair u w = 0 := by
  have he := form_swap P hu.1 hw.1
  rw [hu.2.2 _ hw.1,hw.2.2 _ hu.1,pair_symm hw.1 hu.1 P.S] at he
  exact (mul_eq_zero.mp (show (a-b)*packetPair u w = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hab)

lemma normalize (P : Packets.System v M h) (hu : RealPacket M u) (hn : u ≠ 0)
    (hf : Solves v M h l u) : ∃ a > (0:ℝ), MMode v M h l (a • u) := by
  have ht := pair_pos P.S hu hn
  let a := Real.sqrt (packetPair u u)⁻¹
  have ha : 0 < a := Real.sqrt_pos.mpr (inv_pos.mpr ht)
  have hs := Packets.smul hu a
  refine ⟨a,ha,hs,?_,fun w hw => ?_⟩
  · rw [pair_scale P.S hu a hs,pair_symm hu hs P.S,pair_scale P.S hu a hu,
      ← mul_assoc,← sq,show a^2 = _ from Real.sq_sqrt (inv_pos.mpr ht).le,inv_mul_cancel₀ ht.ne']
  · rw [form_swap P hw hs,form_scale P hu a hw,form_swap P hu hw,hf _ hw,
      pair_symm hw hs P.S,pair_scale P.S hu a hw,pair_symm hu hw P.S,mul_left_comm]

lemma residual_solves (P : Packets.System v M h) {d : Fin k → ℝ}
    (he : ∀ j, MMode v M h (d j) (e j)) (hu : MMode v M h l u) :
    Solves v M h l (Packets.project e u) := by
  have hr := fun j => (he j).1
  have hx := combination hr (coords e u)
  intro w hw
  rw [form_swap P hw (project_real hr hu.1),pair_symm hw (project_real hr hu.1) P.S,
    Packets.project,form_sub P hu.1 hx hw,pair_sub P.S hu.1 hx hw,form_swap P hu.1 hw,hu.2.2 _ hw,
    pair_symm hu.1 hw P.S,mul_sub,form_sum P hr _ hw,pair_sum hr _ hw P.S,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : d j = l
  · rw [form_swap P (hr j) hw,(he j).2.2 _ hw,hj,pair_symm (hr j) hw P.S,mul_left_comm]
  · have hz : coords e u j = 0 := orthogonal P (he j) hu hj
    rw [hz,zero_mul,zero_mul,mul_zero]

lemma residual_perp (S : Scale) (he : ∀ j, RealPacket M (e j))
    (hg : ∀ i j, packetPair (e i) (e j) = if i = j then 1 else 0)
    (hu : RealPacket M u) : MPerp e (Packets.project e u) := by
  intro i
  rw [pair_symm (he i) (project_real he hu) S,Packets.project,pair_sub S hu (combination he _) (he i),
    pair_sum he _ (he i) S,pair_symm hu (he i) S]
  simp [hg,coords]

end Corner.PacketFrame
