module
public import Resonant.PacketFrame.Residual

@[expose] public noncomputable section
namespace Corner.PacketFrame
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

lemma augment (S : Scale) {d : Fin k → ℝ}
    (he : ∀ j, d j ∈ A ∧ MMode v M h (d j) (e j))
    (ho : ∀ i j, i ≠ j → packetPair (e i) (e j) = 0)
    (hl : l ∈ A) (hu : MMode v M h l u) (hp : MPerp e u) (hc : MCount v M h A k) : False := by
  apply Nat.not_succ_le_self k
  apply hc.2
  refine ⟨Fin.cons l d,Fin.cons u e,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hl,hu⟩
    | succ i => exact he i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      exact (pair_symm hu.1 (he j).2.1 S).trans (hp j)
    · exact hp _
    · exact ho _ _ fun h => hij (congrArg Fin.succ h)

theorem basis (P : Packets.System v M h) (hc : MCount v M h A k) :
    ∃ e : Fin k → Packet r, MFrame v M h A e ∧
      ∃ d : Fin k → ℝ, ∀ j, d j ∈ A ∧ MMode v M h (d j) (e j) := by
  obtain ⟨d,e,he,ho⟩ := hc.1
  have hr := fun j => (he j).2.1
  have hg (i j) : packetPair (e i) (e j) = if i = j then 1 else 0 := by
    split
    · subst j
      exact (he i).2.2.1
    · exact ho _ _ ‹_›
  refine ⟨e,⟨hc,hr,hg,?_⟩,d,he⟩
  intro l hl u hu
  refine ⟨coords e u,?_⟩
  by_contra ne
  have hn : Packets.project e u ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have hw := project_real hr hu.1
  have ht := residual_perp P.S hr hg hu.1
  obtain ⟨a,_,ha⟩ := normalize P hw hn (residual_solves P (fun j => (he j).2) hu)
  refine augment P.S he ho hl ha (fun j => ?_) hc
  rw [pair_symm (hr j) ha.1 P.S,pair_scale P.S hw _ (hr j),
    pair_symm hw (hr j) P.S,ht j,mul_zero]

lemma form_diagonal (P : Packets.System v M h) {d : Fin k → ℝ}
    (he : ∀ j, MMode v M h (d j) (e j)) (hF : MFrame v M h A e) (x y : E k) :
    packetForm v M h (packetSum e x) (packetSum e y) = ∑ j, x j * (d j * y j) := by
  have hr := hF.2.1
  have hs := combination hr y
  rw [form_sum P hr _ hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [form_swap P (hr j) hs,(he j).2.2 _ hs,pair_symm hs (hr j) P.S,
    frame_coord hF y j P.S]

end Corner.PacketFrame
