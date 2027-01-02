module
public import Resonant.ModeRank.Cut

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

lemma Cut.stable (G : Cut N S h a) (H : ListAt v N S h) (l : Fin r) :
    ∀ᶠ k in 𝓝 h, ListAt v N S k →
      ∀ z, admissible (N l) z.2.natAbs →
      k^12 < |level (S l) k z - a| ∧ (level (S l) k z < a ↔ level (S l) h z < a) := by
  obtain ⟨i,m,hi,hm⟩ := (H.listed l).tail (a+h^12)
  have hr : ContinuousAt (fun k => a+k^12) h := by fun_prop
  have hf : ∀ᶠ k in 𝓝 h, ∀ z ∈ rect i m, admissible (N l) z.2.natAbs →
      k^12 < |level (S l) k z - a| ∧ (level (S l) k z < a ↔ level (S l) h z < a) := by
    apply (eventually_all_finite (compact_rect i m)).mpr
    intro z _
    by_cases hz : admissible (N l) z.2.natAbs
    · have hs : ∀ᶠ k in 𝓝 h, level (S l) k z < a ↔ level (S l) h z < a := by
        rcases (G.ne l hz).lt_or_gt with he|he
        · filter_upwards [(H.cont l z).eventually (gt_mem_nhds he)] with k hk
          exact iff_of_true hk he
        filter_upwards [(H.cont l z).eventually (lt_mem_nhds he)] with k hk
        exact iff_of_false (not_lt.mpr (le_of_lt hk)) he.not_gt
      have hp : ContinuousAt (fun k => k^12) h := by fun_prop
      filter_upwards [hs,hp.eventually_lt ((H.cont l z).sub continuousAt_const).abs (G.gap _ _ hz)]
        with k hk hl
      exact fun _ => ⟨hl,hk⟩
    exact Eventually.of_forall fun _ h' => (hz h').elim
  filter_upwards [hf,hr.eventually_lt (H.cont l (i,0)) hi,hr.eventually_lt (H.cont l (0,m)) hm]
    with k hk hl hn
  intro H' z hz
  by_cases hb : z ∈ rect i m
  · exact hk z hb hz
  have he := (H.listed l).outside hi hm hb
  have he' := (H'.listed l).outside hl hn hb
  refine ⟨lt_of_lt_of_le ?_ (le_abs_self _),iff_of_false ?_ ?_⟩
  · linarith
  · linarith [show 0 ≤ k^12 by positivity]
  · linarith [show 0 ≤ h^12 by positivity]

lemma Cut.near (G : Cut N S h a) (H : ListAt v N S h) :
    ∀ᶠ k in 𝓝 h, ListAt v N S k →
      Cut N S k a ∧ amount N S k (Iio a) = amount N S h (Iio a) := by
  have hp : ContinuousAt (fun k => k^8) h := by fun_prop
  filter_upwards [eventually_all.mpr (G.stable H),hp.eventually (lt_mem_nhds G.inside)]
    with k hk hl
  intro H'
  refine ⟨⟨hl,fun l z hz => (hk l H' z hz).1⟩,Finset.sum_congr rfl ?_⟩
  intro l _
  congr 1
  ext z
  exact and_congr_right fun hz => (hk l H' z hz).2

end Corner.ModeRank
