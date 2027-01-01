module
public import Resonant.PairRegime.Radii

@[expose] public noncomputable section
namespace Corner.PairRegime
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
open SlowScale
variable {u : ι → Item} {z : Item}

structure Numbers (R : Regime ι) (a : ℝ) (f g : ι → ℝ) : Prop where
  pos : 0 < a
  first : Cost R false f
  second : Cost R false g
  inv : Cost R false (fun i => (f i)⁻¹)
  plus : Cost R false (fun i => (f i+g i)⁻¹)
  minus : Cost R false (fun i => (f i-g i)⁻¹)

def admissible (R : Regime ι) (a : ℝ) (f g : ι → ℝ) (x : ℝ × ι) : Set Item :=
  {z | z.Valid ∧ a ≤ z.a ∧ z.a ≤ 3*a ∧ z.B = f x.2 ∧ z.C = g x.2 ∧
    z.ε = error R x ∧ (error R x)⁻¹ < z.r}

lemma along (h : Numbers R a f g) :
    Family (RankOne.across (SlowScale.narrow R) (admissible R a f g)) Prod.snd := by
  let S := SlowScale.narrow R
  let A := admissible R a f g
  let V := RankOne.across S A
  have ht : Tendsto Prod.fst V.l S.l := RankOne.range_fst _ _
  have hh : ∀ᶠ p in V.l, p.2 ∈ A p.1 := RankOne.over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  have hs {q : ι → ℝ} (hc : Cost R false q) : Slow V (fun p => q p.1.2) :=
    (rebase hc).pull (i₀ := Prod.fst) ht (fun _ => rfl)
  have he : Cost V true (fun p => error R p.1) :=
    RankOne.pull (σ := Prod.fst) (error_flat R) ht (fun _ => rfl)
  refine ⟨hh.mono fun _ hi => hi.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (Slow.const V (3*a)).mono
    filter_upwards [hh] with p hi
    rw [abs_of_pos hi.1.pos]
    exact hi.2.2.1.trans (le_abs_self _)
  · apply (Slow.const V a⁻¹).mono
    filter_upwards [hh] with p hi
    rw [abs_of_pos (inv_pos.mpr hi.1.pos),abs_of_pos (inv_pos.mpr h.pos)]
    exact one_div_le_one_div_of_le h.pos hi.2.1 |>.trans_eq' (one_div _) |>.trans_eq (one_div _)
  · exact (hs h.first).mono (hh.mono fun _ hi => (congrArg abs hi.2.2.2.1).le)
  · exact (hs h.second).mono (hh.mono fun _ hi => (congrArg abs hi.2.2.2.2.1).le)
  · apply (hs h.inv).mono
    filter_upwards [hh] with p hi
    rw [hi.2.2.2.1]
  · apply (hs h.plus).mono
    filter_upwards [hh] with p hi
    rw [hi.2.2.2.1,hi.2.2.2.2.1]
  · apply (hs h.minus).mono
    filter_upwards [hh] with p hi
    rw [hi.2.2.2.1,hi.2.2.2.2.1]
  · apply Cost.of_le he
    filter_upwards [hh,ht.eventually ((Germ.ordered_snd R).eventually R.pos)] with p hi hp
    have h₀ : 0 < error R p.1 := Real.rpow_pos_of_pos hp _
    rw [Real.norm_of_nonneg (inv_pos.mpr hi.1.radius).le,Real.norm_of_nonneg h₀.le]
    exact (inv_lt_comm₀ hi.1.radius h₀).mpr hi.2.2.2.2.2.2 |>.le
  · exact he.congr (hh.mono fun _ hi => hi.2.2.2.2.2.1)

end Corner.PairRegime
