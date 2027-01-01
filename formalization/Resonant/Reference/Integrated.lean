module
public import Resonant.Reference.AverageSymbol

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace NormalODE
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O K : Set X} {P : Set Y}
    {x e : X} {F G : X → Line} {σ t s : ℝ} {m n : ℤ} {i j k : ℕ}

variable {B : Set (X × ℝ)} {u : X × ℝ → Line}

lemma avg_pd (hu : Reg B u) (hb : IsOpen B) (ho : IsOpen O) (hm : O ×ˢ unitI ⊆ B)
    (e : X) : EqOn (pd (avg u) e) (avg (pd u (e,0))) O := by
  intro x hx
  ext s
  rw [← horizontal (avg_reg hu hb ho hm) hx s e,avg_fderiv hu hb (fun _ ht => hm ⟨hx,ht⟩)]
  exact integral_congr_ae (Eventually.of_forall fun t => congrArg ((1:ℝ) • ·)
    (horizontal hu (hm ⟨hx,t.2⟩) s (e,0)))

lemma avg_rd (hu : Reg B u) (hb : IsOpen B) (ho : IsOpen O) (hm : O ×ˢ unitI ⊆ B)
    (j : ℕ) : EqOn (rd (avg u) j) (avg (rd u j)) O := by
  induction j with
  | zero => simp only [rd_zero]; exact fun _ _ => rfl
  | succ j ih =>
    intro x hx
    rw [rd_succ,rd_succ]
    change deriv (rd (avg u) j x) = _
    rw [ih hx]
    ext s
    rw [← vertical (avg_reg (hu.line j) hb ho hm) hx s,
      avg_fderiv (hu.line j) hb (fun _ ht => hm ⟨hx,ht⟩)]
    exact integral_congr_ae (Eventually.of_forall fun t => congrArg ((1:ℝ) • ·)
      (vertical (hu.line j) (hm ⟨hx,t.2⟩) s))

omit [NormedSpace ℝ X] in
lemma avg_size (hu : NormalODE.Size B σ m u) (hm : O ×ˢ unitI ⊆ B) :
    NormalODE.Size O σ m (avg u) := by
  intro K hk hc
  obtain ⟨C,hC,hs⟩ := hu _ ((prod_mono hk (Subset.refl _)).trans hm) (hc.prod isCompact_Icc)
  refine ⟨C,hC,hs.mono fun s h x hx => ?_⟩
  rw [avg_val,← Real.norm_eq_abs]
  conv_rhs => rw [← mul_one (C * _),← sub_zero (1:ℝ),← abs_of_nonneg (sub_nonneg.mpr zero_le_one)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
  rw [Real.norm_eq_abs]
  rw [uIoc_of_le zero_le_one] at hz
  exact h _ ⟨hx,Ioc_subset_Icc_self hz⟩

lemma avg_order (hu : Order B σ m u) (hb : IsOpen B) (ho : IsOpen O) (hm : O ×ˢ unitI ⊆ B) :
    Order O σ m (avg u) := by
  refine ⟨avg_reg hu.reg hb ho hm,fun k => ?_⟩
  induction k generalizing u with
  | zero => exact avg_size hu.size hm
  | succ k ih =>
    exact ⟨avg_size hu.size hm,fun e =>
      (ih (hu.dir (e,0))).congr ho (avg_pd hu.reg hb ho hm e)⟩

lemma avg_symbol (hu : Symbol B σ m u) (hb : IsOpen B) (ho : IsOpen O) (hm : O ×ˢ unitI ⊆ B) :
    Symbol O σ m (avg u) :=
  fun j => (avg_order (hu j) hb ho hm).congr ho (avg_rd hu.reg hb ho hm j)

end Corner.RefBuild
