module
public import Resonant.ModeRank.Seeds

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

lemma ListAt.cuts (H : ListAt v N S h) (hm : (4*(r:ℝ)+4)*h^2 < 1) :
    ∃ t, h^10 < t ∧ Cut N S h (-t) ∧ Cut N S h t := by
  obtain ⟨i,hi,he⟩ := H.avoid hm
  have hp := seed_lower H.small.1 i
  have ht : 0 < seed h i := lt_trans (pow_pos H.small.1 _) hp
  have hu := seed_upper H.small.1 hm hi
  have ha (a : ℝ) (ha : |a| = seed h i) : Cut N S h a := by
    refine ⟨by rw [ha]; linarith [show 0 ≤ h^12 by positivity],?_⟩
    intro l z hz
    apply lt_of_lt_of_le _ (abs_abs_sub_abs_le _ _)
    rw [ha]
    by_cases hg : |level (S l) h z| ≤ h^8
    · exact he ⟨l,z,hz,abs_le.mp hg⟩
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact ⟨_,hp,ha _ ((abs_neg _).trans (abs_of_pos ht)),ha _ (abs_of_pos ht)⟩

lemma cuts (H : BandRank.Models v N S F) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    ListAt v N S h ∧ ∃ t, h^10 < t ∧ Cut N S h (-t) ∧ Cut N S h t := by
  have ht : Tendsto (fun h : ℝ => (4*(r:ℝ)+4)*h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4*(r:ℝ)+4)).mul (Azimuth.small.pow 2)
  filter_upwards [list_at H,ht.eventually (gt_mem_nhds zero_lt_one)] with h hh hm
  exact ⟨hh,hh.cuts hm⟩

end Corner.ModeRank
