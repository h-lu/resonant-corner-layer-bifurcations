module
public import Resonant.PairBranches.Cases

@[expose] public noncomputable section
namespace Corner.PairBranches
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}
open PairLocation

def One (z : Item) (d x y : ℝ) := z.t < 0 ∧ |x - z.axis| < d/4 ∧ y < d/4
def Both (z : Item) (d x y : ℝ) :=
  z.t*(z.B+z.C) < 0 ∧ |x - z.mixed| < d/4 ∧ |y - z.mixed| < d/4

def Located (z : Item) (d : ℝ) (x : E 4) :=
  ‖x‖ ≤ d ∨ One z d (fst z x) (snd z x) ∨ One z d (snd z x) (fst z x) ∨
    Both z d (fst z x) (snd z x)

lemma fourth (hf : Cost R true f) : ∀ᶠ i in R.l, |f i| < R.h i/4 := by
  filter_upwards [slow_bound (show (0:ℝ) < 1/4 by positivity) hf] with i hi
  linarith

lemma one (h : Parts R u f g) (hf : Vanish R u f g) (hg : Cost R true g) :
    ∀ᶠ i in R.l, One (u i) (R.h i) (f i) (g i) := by
  obtain ⟨ht,hv⟩ := single h hf hg
  filter_upwards [ht,fourth hv,fourth hg] with i hi he hj
  exact ⟨hi,he,(le_abs_self _).trans_lt hj⟩

lemma locate (h : PairRegime.Family R u) (hd : Decides R)
    (hx : ∀ᶠ i in R.l, X i ∈ EndCriteria.roots (u i).W (u i).r) :
    ∀ᶠ i in R.l, Located (u i) (R.h i) (X i) := by
  have H := parts h hd hx
  rcases alternative H with hf|hf <;> rcases alternative H.swap with hg|hg
  · filter_upwards [fourth hf,fourth hg,R.pos] with i hi hj hp
    left
    unfold fst at hi
    unfold snd at hj
    rw [abs_of_nonneg (norm_nonneg _)] at hi hj
    apply le_of_sq_le_sq _ hp.le
    rw [(u i).D.norm_sq]
    nlinarith [norm_nonneg ((u i).D.fst (X i)),norm_nonneg ((u i).D.snd (X i))]
  · exact (one H.swap hg hf).mono fun _ hi => .inr (.inr (.inl hi))
  · exact (one H hf hg).mono fun _ hi => .inr (.inl hi)
  · obtain ⟨ht,hl⟩ := both H hf hg
    have hr := (both H.swap hg hf).2
    filter_upwards [ht,fourth hl,fourth hr] with i hi he hj
    exact .inr (.inr (.inr ⟨hi,he,hj⟩))

theorem cover (h : PairRegime.Family R u) :
    ∀ᶠ i in R.l, ∀ x ∈ EndCriteria.roots (u i).W (u i).r, Located (u i) (R.h i) x := by
  let A i := EndCriteria.roots (u i).W (u i).r
  let S := RankOne.across R A
  have hu : PairRegime.Family S (fun p => u p.1) :=
    h.pull (i₀ := Prod.fst) (RankOne.range_fst _ _) (fun _ => rfl)
  have hx : ∀ᶠ p in S.l, p.2 ∈ A p.1 :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  change ∀ᶠ p in S.l, Located (u p.1) (S.h p) p.2
  apply SlowScale.test
  intro U hU
  let T := refineAt S hU
  exact locate (R := T) (X := Prod.snd)
    (hu.pull (i₀ := id) (tendsto_id.mono_left hU) (fun _ => rfl))
    (decides hU) (hx.filter_mono hU)

end Corner.PairBranches
