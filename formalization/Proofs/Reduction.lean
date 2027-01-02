module
public import Proofs.Hopf
public import Waves.Cells

/-! The whole-plane equation in §2, with the single global matching bound. -/
public noncomputable section
namespace Tangential
open Set

lemma BoundedField.neg {f : Field} (h : BoundedField f) : BoundedField (-f) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun x hx => by simpa using hB x hx⟩

lemma BoundedField.sub {f g : Field} (hf : BoundedField f) (hg : BoundedField g) :
    BoundedField (f-g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨B+C,fun x hx => (abs_sub _ _).trans (add_le_add (hB x hx) (hC x hx))⟩

lemma BoundedField.le_sup {f : Field} (h : BoundedField f) (x : Pt) :
    |f x| ≤ supAbs univ f := by
  obtain ⟨B,hB⟩ := h
  apply le_csSup _ (mem_image_of_mem (fun x => |f x|) (mem_univ x))
  exact ⟨B,by rintro _ ⟨y,hy,rfl⟩; exact hB y hy⟩

lemma MatchedLine.lift {V : Line} (hV : MatchedLine V) : Matched (liftLine V) := by
  obtain ⟨h,he,B,hB⟩ := hV
  exact ⟨contDiff_line h,fun x => by rw [lap_line]; exact he _, B, fun x _ => hB x.1⟩

lemma MatchedLine.sub_iff {V : Line} (hV : MatchedLine V) (w : Field) :
    Matched (liftLine V - w) ↔ DeficitPDE V w ∧ BoundedField w := by
  have hl := hV.lift
  constructor
  · rintro ⟨hreg,hpde,hb⟩
    have hw : ContDiff ℝ 2 w := by
      have h : ContDiff ℝ 2 (liftLine V - (liftLine V - w)) := hl.1.sub hreg
      rwa [sub_sub_cancel] at h
    refine ⟨⟨hw,fun x => ?_⟩,?_⟩
    · specialize hpde x
      rw [lap_sub hl.1.contDiffAt hw.contDiffAt, Pi.sub_apply] at hpde
      change -lap w x + 2 * liftLine V x * w x = _
      nlinarith [hl.2.1 x]
    · have hc := hl.2.2.sub hb
      have h : (fun x : Pt => liftLine V x - |x.1|) -
          (fun x : Pt => (liftLine V - w) x - |x.1|) = w := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rwa [h] at hc
  · rintro ⟨⟨hw,he⟩,hb⟩
    refine ⟨hl.1.sub hw,fun x => ?_,?_⟩
    · rw [lap_sub hl.1.contDiffAt hw.contDiffAt,Pi.sub_apply]
      specialize he x
      change -lap w x + 2 * liftLine V x * w x = _ at he
      nlinarith [hl.2.1 x]
    · have h : (fun x : Pt => (liftLine V - w) x - |x.1|) =
          (fun x : Pt => liftLine V x - |x.1|) - w := by
        funext x
        simp only [Pi.sub_apply]
        ring
      rw [h]
      exact hl.2.2.sub hb

lemma DeficitPDE.nonneg {V : Line} {w : Field}
    (he : DeficitPDE V w) (hb : BoundedField w) (hV : ∀ s, 0 ≤ V s) :
    ∀ x, 0 ≤ w x := by
  have h : ∀ x, (-w) x ≤ 0 := by
    apply plane_nonpos (f := -w) he.1.neg hb.neg
    intro a ha
    refine ⟨a^2,by positivity,fun x hx => ?_⟩
    rw [lap_neg, Pi.neg_apply]
    rw [Pi.neg_apply] at hx
    nlinarith [hV x.1, he.2 x, mul_nonpos_of_nonneg_of_nonpos (hV x.1) (show w x ≤ 0 by linarith)]
  simpa only [Pi.neg_apply,neg_nonpos] using h

lemma DeficitPDE.alternative {V : Line} {w : Field} (he : DeficitPDE V w)
    (hb : BoundedField w) (hV : Continuous V) (hn : ∀ s, 0 ≤ V s) :
    w = 0 ∨ PositiveCell V w := by
  have h := strong_minimum (V := fun x => 2*V x.1) he.1
    (continuous_const.mul (hV.comp continuous_fst)) (he.nonneg hb hn)
    (fun x => by nlinarith [he.2 x, sq_nonneg (w x)])
  exact h.imp_right fun hp => ⟨he,hb,hp⟩

/-- Lemma 2.1, both directions of the PDE and matching reduction.
No periodicity or limit of translates is used. -/
theorem MatchedLine.reduction {V : Line} (hV : MatchedLine V) (hn : ∀ s, 0 ≤ V s)
    (w : Field) : Matched (liftLine V - w) ↔ w = 0 ∨ PositiveCell V w := by
  constructor
  · intro h
    obtain ⟨he,hb⟩ := (hV.sub_iff w).1 h
    exact he.alternative hb hV.1.continuous hn
  · rintro (rfl|hw)
    · simpa using hV.lift
    · exact (hV.sub_iff _).2 ⟨hw.1,hw.2.1⟩

theorem Matched.below {U : Field} {V : Line} (h : Matched U)
    (hV : MatchedLine V) (hn : ∀ s, 0 ≤ V s) :
    U = liftLine V ∨ ∀ x, U x < V x.1 := by
  have hu : Matched (liftLine V - (liftLine V - U)) := by simpa
  rcases (hV.reduction hn _).1 hu with hz|hp
  · exact Or.inl (sub_eq_zero.mp hz).symm
  · exact Or.inr (fun x => sub_pos.mp (hp.2.2 x))

theorem MatchedLine.unique_nonneg {V W : Line} (hV : MatchedLine V) (hW : MatchedLine W)
    (hv : ∀ s, 0 ≤ V s) (hw : ∀ s, 0 ≤ W s) : V = W := by
  rcases hV.lift.below hW hw with e|h
  · exact funext fun s => congrFun e (s,0)
  rcases hW.lift.below hV hv with e|g
  · exact funext fun s => congrFun e.symm (s,0)
  exact (lt_asymm (h (0,0)) (g (0,0))).elim

/-- The lower amplitude estimate of Proposition 2.3 needs no attained maximum. -/
theorem PositiveCell.amplitude {V : Line} {W : Field} (h : PositiveCell V W)
    {m : ℝ} (hm : ∀ s, m ≤ 2 * V s) : m ≤ supAbs univ W := by
  by_contra! hb
  have hz : ∀ x, W x ≤ 0 := by
    apply plane_nonpos h.1.1 h.2.1
    intro a ha
    refine ⟨(m - supAbs univ W)*a, mul_pos (sub_pos.mpr hb) ha, fun x hx => ?_⟩
    have hu := (le_abs_self _).trans (h.2.1.le_sup x)
    calc
      _ ≤ (2 * V x.1 - W x) * W x :=
        mul_le_mul (sub_le_sub (hm x.1) hu) hx ha.le (by linarith [hm x.1])
      _ = _ := by nlinarith [h.1.2 x]
  exact (h.2.2 0).not_ge (hz 0)

end Tangential
