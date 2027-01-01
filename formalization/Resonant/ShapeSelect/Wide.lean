module
public import Resonant.ShapeTrial.Along
public import Resonant.Confinement.Approx

@[expose] public noncomputable section
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : Block v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}

lemma enlarge (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (he : coefficient S γ C ≤ A) (hs : Space ρ h γ A n)
    (hb : cell v (B.Y ρ) h n m ≤ γ/4) :
    Margin (B.levels ρ) h n m (cell v (B.Y ρ) h n m) (width A h) := by
  have ha := H.coefficient_pos
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg h)
  have hh := H.valid.hp
  have hp : 0 < ρ := H.valid.rho
  have hn : n ≠ 0 := by
    intro hn
    have ht := hs.large
    rw [hn,Nat.cast_zero,mul_zero] at ht
    linarith
  have h₀ : cell v (B.Y ρ) h n m ≤ γ/2 := hb.trans (by linarith [H.ground.pos])
  have hl := spacing (B := B) (h := h) (m := m) (show n-1 < n by omega) hp
  have hr := spacing (B := B) (h := h) (m := m) (Nat.lt_succ_self n) hp
  have ht := mul_lt_mul_of_pos_right hs.large (sq_pos_of_pos hh)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n)) (sq_nonneg ρ))
    (sq_nonneg h)
  have hl' : cell v (B.Y ρ) h (n-1) m ≤ γ/2 :=
    le_trans (sub_nonneg.mp (le_trans (by positivity) hl)) h₀
  refine ⟨hn,?_,?_,fun s => ?_⟩
  · unfold width
    linarith only [hl,ht,hf,(abs_le.mp (cell_bound H hl' true)).2,
      mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
  · rcases le_total (cell v (B.Y ρ) h (n+1) m) (γ/2) with he|he
    · unfold width
      linarith only [hr,ht,hf,hu,(abs_le.mp (cell_bound H he false)).1,
        mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
    linarith only [hb,hs.small,cell_large H he false]
  unfold width
  linarith only [hf,cell_bound H h₀ s]


lemma control (H : ShapeSpeed.Control B S (ρ,h) γ C D) :
    Corner.Duo.Controls ((H.valid.bound S).problem 0) (B.Y ρ) h := by
  have Ha : Rungs.Arc S (B.Y ρ) h (margin S γ) :=
    ⟨H.valid,H.small,(GroundBand.margin_le H.ground).trans (by norm_num)⟩
  intro y
  have ht := Ha.controls (right_mem_Icc.mpr zero_le_one) y 0
  rw [Rungs.endpoint] at ht
  exact ht

def cap (S : Scale) (γ : ℝ) := γ/4+|S.d|

lemma cluster (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (R : Resolution ((H.valid.bound S).problem 0))
    (he : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) :
    Doublet.Cluster R (B.Y ρ) h (cell v (B.Y ρ) h n 0) (width A h) (cap S γ)
      (ix n false) (ix n true) := by
  have hp := width_pos (H.coefficient_pos.trans_le he) H.valid.hp
  have ht := enlarge H he hs hb
  have hm := marks H.ground.potential (H.valid.bound S) R (L := B.levels ρ)
    (fun k => H.ordered k 0)
  refine ⟨control H,hp,hr,add_nonneg (by linarith [H.ground.pos]) (abs_nonneg _),
    add_le_add hb (le_abs_self _),?_⟩
  exact fun _ hk => (ht.rim H.valid.hp hp).inside ht.pos hm hk.le

end Corner.ShapeSelect
