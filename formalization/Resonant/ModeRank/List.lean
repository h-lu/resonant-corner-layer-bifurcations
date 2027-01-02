module
public import Resonant.ModeRank.Grid
public import Resonant.BandRank.Minimum

@[expose] public noncomputable section
namespace Corner.ModeRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)

open PacketSpace (band)
open BandRank (Slice)
open HarmonicBlock
open Module
open Centers (admissible)
variable {r k n m i j p : ℕ} {v : Normal} {M : Cylinder} {h a b c t ε δ ρ C : ℝ}
  {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {P : Packets.System v (single M) h}
variable {N : Fin r → Cylinder} {q : Fin r → ℕ} {S : Fin r → Levels}
  {F : Fin r → Traveling} {z : ℤ × ℤ}

structure ListAt (v : Normal) (N : Fin r → Cylinder) (S : Fin r → Levels) (h : ℝ) : Prop where
  small : 0 < h ∧ h ≤ 1
  systems : Nonempty (Packets.System v N h)
  listed : ∀ l, Listed v (N l) (S l) h
  cont : ∀ l z, ContinuousAt (fun t => level (S l) t z) h
  slices : ∃ q : Fin r → ℕ, ∀ l, Slice v (N l) h (q l)

lemma list_at (H : BandRank.Models v N S F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ListAt v N S h := by
  have hr : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l, Listed v (N l) (S l) h ∧
      ∀ z, ContinuousAt (fun t => level (S l) t z) h := by
    apply eventually_all.mpr
    intro l
    obtain ⟨he,_,c,hc,C,hC,ε,hε,p,hl,_⟩ := H.waves l
    filter_upwards [Strip.valid (H.smooth l),Azimuth.exact_levels H.cal (H.smooth l) he,
      Ioo_mem_nhdsGT hε] with h hd ha hp
    exact ⟨⟨hp.1,Azimuth.spectrum H.cal hd,ha⟩, fun z =>
      (hl _ _ _).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hp)⟩
  let R : Away.Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩
  filter_upwards [hr,H.all R,R.scale] with h hh h₁ h₂
  exact ⟨h₂,h₁.1,fun l => (hh l).1,fun l => (hh l).2,h₁.2⟩

def amount (N : Fin r → Cylinder) (S : Fin r → Levels) (h : ℝ) (A : Set ℝ) :=
  ∑ l, (grid (N l) (S l) h A).ncard

lemma ListAt.count (H : ListAt v N S h) (ha : ∀ a ∈ A, |a| ≤ h^8) :
    MCount v N h A (amount N S h A) ∧ amount N S h A ≤ 4*r := by
  obtain ⟨P⟩ := H.systems
  obtain ⟨q,hq⟩ := H.slices
  have hb : BddAbove A := ⟨h^8,fun a he => (le_abs_self a).trans (ha a he)⟩
  have he : finrank ℝ (band v N h A) = amount N S h A := by
    rw [total P hq ha]
    exact Finset.sum_congr rfl fun l _ =>
      (H.listed l).rank (PacketParts.system P l).some (hq l) ha hb
  rw [← he]
  obtain ⟨hf,hl⟩ := BandRank.size P hq ha
  exact ⟨PacketSpace.count P,hl⟩

lemma ListAt.covers (H : ListAt v N S h) {w : Packet r} (hw : MMode v N h a w) :
    ∃ l z, admissible (N l) z.2.natAbs ∧ level (S l) h z = a := by
  obtain ⟨P⟩ := H.systems
  obtain ⟨l,m,_,hm,f,hf⟩ := PacketSpace.hit P hw
  obtain ⟨D⟩ := (H.listed l).spec
  obtain ⟨i,hi⟩ := D.covers _ _ _ hf
  obtain ⟨j,hj⟩ := number_bij.2 i
  exact ⟨l,(j,m),hm,by simpa [(H.listed l).formula D,hj] using hi⟩

end Corner.ModeRank
