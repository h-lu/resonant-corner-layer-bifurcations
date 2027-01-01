module
public import Resonant.CenterRank.Range

@[expose] public noncomputable section
namespace Corner.CenterRank
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

open Module PacketFrame
variable {i : Fin r} {m : ℕ} {d : ℤ} {j : Fin r} {f g : Wave} {α : ℂ}
variable {ξ ζ u₀ w₀ : Wave} {β : ℂ}
variable {D : Cylinder} {p q : ℕ}
variable {L : Levels} {ψ : Traveling} {c : ℝ}
open HarmonicBlock
variable {V W : Packet 1} {T : Fin k → Packet 1}

def box (h : ℝ) := Icc (-(h^9)) (h^9)

lemma selected (hv : Calibrated v) (hm : ModelSmooth D) (hw : Waves v D L ψ)
    (hs : MeanWindow.Separate v D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, MeanWindow.Center D L h n m →
      Selected v D L ψ h n m (box h) := by
  filter_upwards [MeanWindow.pairs hv hm hw hs,MeanWindow.centered hv hm hw 9,
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one)] with h hp hf hh n m hc
  have h₀ := (hp n m hc).cc.valid.hp
  exact ⟨hp n m hc,hh,fun _ h => (abs_le.mpr h).trans
    (pow_le_pow_of_le_one h₀.le hh.le (by decide)),fun σ => abs_le.mp ((hf n m hc).2 σ)⟩

lemma Selected.hit (R : Selected v D L ψ h n m A)
    (hV : MMode v (single D) h a V) (ha : |a| ≤ h^8) :
    ∃ σ, a = L h n m σ := by
  obtain ⟨P⟩ := R.system
  obtain ⟨j,d,_,hd,f,hf⟩ := PacketSpace.hit P hV
  exact (R.exclude R.small hd hf ha).2

lemma edge (hh : 0 < h) (ht : h < 1/2) (ha : h^8 < |a| ∨ |a| ≤ h^10) :
    h^(10:ℝ) ≤ |a - -(h^9)| ∧ h^(10:ℝ) ≤ |a - h^9| := by
  norm_cast
  have hu : 2*h^10 < h^9 := by linarith only [mul_lt_mul_of_pos_right ht (pow_pos hh 9)]
  have hv : 2*h^9 < h^8 := by linarith only [mul_lt_mul_of_pos_right ht (pow_pos hh 8)]
  rcases ha with ha|ha
  · rcases lt_abs.mp ha with ha|ha <;> constructor <;> rw [le_abs] <;>
      first | left; linarith [pow_pos hh 9] | right; linarith [pow_pos hh 9]
  have hx := abs_le.mp ha
  exact ⟨(le_abs.mpr (.inl (by linarith))),(le_abs.mpr (.inr (by linarith)))⟩

def rank (m : ℕ) := if m = 0 then 2 else 4

theorem band (hv : Calibrated v) (hm : ModelSmooth D) (hw : Waves v D L ψ)
    (hs : MeanWindow.Separate v D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, MeanWindow.Center D L h n m →
      IsBand v (single D) h (-(h^9)) (h^9) 10 (rank m) ∧
      Covers v (single D) h (-(h^9)) (h^9) 8 := by
  filter_upwards [selected hv hm hw hs,MeanWindow.centered hv hm hw 10,
    Azimuth.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with h hp hf ht n m hc
  have R := hp n m hc
  have hh := R.cc.valid.hp
  have hr : MCount v (single D) h (box h) (rank m) := by
    rw [rank]
    split
    · subst m
      exact R.one_count
    · exact R.two_count (Nat.pos_of_ne_zero ‹_›)
  refine ⟨⟨neg_le_self (by positivity),hr,?_⟩,?_⟩
  · intro a u hu
    apply edge hh ht
    by_cases he : h^8 < |a|
    · exact .inl he
    obtain ⟨σ,rfl⟩ := R.hit hu (le_of_not_gt he)
    exact .inr ((hf n m hc).2 σ)
  intro a u hu ha
  norm_cast at ha
  obtain ⟨σ,rfl⟩ := R.hit hu ha
  exact R.included σ

end Corner.CenterRank
