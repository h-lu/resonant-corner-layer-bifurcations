module
public import Resonant.BandRank.Span

@[expose] public noncomputable section
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}

structure Slice (v : Normal) (Y : Cylinder) (h : ℝ) (m : ℕ) : Prop where
  small : 0 < h ∧ h ≤ 1
  allowed : admissible Y m
  count : ∃ p ≤ 2, CCount v Y h m (Icc (-(h^3)) (h^3)) p
  only : ∀ j, admissible Y j → ∀ a, |a| ≤ h^8 → ∀ f, CMode v Y h j a f → j = m

lemma slices (hw : Waves v Y L ψ) (hs : MeanWindow.Separate v Y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ m, Slice v Y h m := by
  filter_upwards [MeanWindow.degree hs,MeanWindow.level_law hw,
    eventually_mem_nhdsWithin, Azimuth.small.eventually (Iic_mem_nhds zero_lt_one)]
    with h hd he hp hh
  obtain ⟨c,C,hl⟩ := he
  by_cases hx : ∃ m, admissible Y m ∧ ∃ a, |a| ≤ h^8 ∧ ∃ f, CMode v Y h m a f
  · obtain ⟨m,hm,ha⟩ := hx
    exact ⟨m,⟨hp,hh⟩,hm,hl.2.1 m hm,fun j hj _ hb f hf => hd j m hj hm ⟨_,hb,f,hf⟩ ha⟩
  have h₀ : admissible Y 0 := .inr rfl
  exact ⟨0,⟨hp,hh⟩,h₀,hl.2.1 0 h₀,fun j hj _ hb f hf =>
    (hx ⟨j,hj,_,hb,f,hf⟩).elim⟩

lemma Slice.rank (P : Packets.System v M h) (H : Slice v (M l) h m) :
    FiniteDimensional ℝ (MeridianSpan v (M l) h m (h^3)) ∧
      finrank ℝ (MeridianSpan v (M l) h m (h^3)) ≤ 4 := by
  obtain ⟨p,hp,hc⟩ := H.count
  have hi := span_rank ((P.bound l).data P.matchProfile m) (P.regular l (m:ℤ)) hc
  exact ⟨hi.1,hi.2.trans (by omega)⟩

lemma real (hu : u ∈ band v M h A) : RealPacket M u := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨_,_,ht⟩ := hu; exact ht.1
  | zero => exact Packets.zero _
  | add _ _ _ _ hi hj => exact Packets.add hi hj
  | smul _ _ _ hi => exact Packets.smul hi _

lemma active (P : Packets.System v M h) (H : Slice v (M l) h m)
    (ha : ∀ a ∈ A, |a| ≤ h^8) (hu : u ∈ band v M h A) (hd : d.natAbs ≠ m) :
    u l d = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,hb,ht⟩ := hu
    by_contra hn
    obtain ⟨f,hf,_⟩ := PacketSpace.component P ht hn
    exact hd (H.only _ (PacketSpace.index ht.1 hn) a (ha _ hb) f hf)
  | zero => rfl
  | add _ _ _ _ hi hj => simp [hi,hj]
  | smul _ _ _ hi => simp [hi]

lemma member (P : Packets.System v M h)
    (ha : ∀ a ∈ A, |a| ≤ b) (hu : u ∈ band v M h A) (l : Fin r) (m : ℕ) :
    u l m ∈ MeridianSpan v (M l) h m b := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,hb,ht⟩ := hu
    by_cases hn : u l (m:ℤ) = 0
    · rw [hn]; exact Submodule.zero_mem _
    obtain ⟨f,hf,z,hz⟩ := PacketSpace.component P ht hn
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,ha _ hb,hf⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => exact Submodule.smul_of_tower_mem _ c hi

end Corner.BandRank
