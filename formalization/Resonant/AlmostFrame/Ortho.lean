module
public import Resonant.AlmostFrame.Inner

@[expose] public noncomputable section
namespace Corner.AlmostFrame
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Away JetEnergy
variable {ι : Type} {R : Regime ι} {k n m : ℕ} {b : Bool} {c d : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {x y u v : ι → Y} {w : ι → Fin k → Y}

def rem (x : Y) (w : Fin k → Y) := x - ∑ j, ⟪w j,x⟫ • w j

lemma orthogonal {z : Y} {e : Fin k → Y} (he : Orthonormal ℝ e) (j : Fin k) :
    ⟪e j,normalize (rem z e)⟫ = 0 := by
  unfold normalize rem
  rw [real_inner_smul_right,inner_sub_right,he.inner_right_fintype,sub_self,mul_zero]

lemma insert {z : Y} {e : Fin k → Y} (he : Orthonormal ℝ e) (hn : 0 < ‖rem z e‖) :
    Orthonormal ℝ (Fin.cons (normalize (rem z e)) e : Fin (k+1) → Y) := by
  apply orthonormal_iff_ite.mpr
  intro j l
  cases j using Fin.cases <;> cases l using Fin.cases
  · simp [normalize,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  · rw [real_inner_comm]
    simp [orthogonal he,Ne.symm (Fin.succ_ne_zero _)]
  · simp [orthogonal he]
  · simp [orthonormal_iff_ite.mp he]

def Near (R : Regime ι) (w : ι → Fin k → Y) :=
  ∀ j l, Approx R (fun i => ⟪w i j,w i l⟫) (fun _ => if j = l then 1 else 0)

lemma Near.unit (hw : Near R w) (j : Fin k) :
    Approx R (fun i => ⟪w i j,w i j⟫) (fun _ => 1) := by
  simpa using hw j j

lemma Near.bounded (hw : Near R w) (j : Fin k) :
    Cost R false (fun i => w i j) := cost_unit (hw.unit j)

lemma remove (hx : Cost R false x) (hw : ∀ j, Cost R false (fun i => w i j))
    (he : ∀ j, Cost R true (fun i => ⟪w i j,x i⟫)) :
    Approx R (fun i => rem (x i) (w i)) x := by
  refine ⟨hx,((Cost.zero R true).sub (Cluster.sum_cost Finset.univ
    (fun j => flat_smul (he j) (hw j)))).congr (Eventually.of_forall fun i => ?_)⟩
  dsimp only [rem]
  abel

theorem rectify (hw : Near R w) :
    ∃ e : ι → Fin k → Y, (∀ᶠ i in R.l, Orthonormal ℝ (e i)) ∧
      ∀ j, Approx R (fun i => e i j) (fun i => w i j) := by
  induction k with
  | zero =>
    exact ⟨w,Eventually.of_forall fun _ => orthonormal_iff_ite.mpr fun j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩
  | succ k ih =>
    have hw' : Near R (fun i j => w i (Fin.succ (n := k) j)) := fun j l => by
      simpa using hw j.succ l.succ
    obtain ⟨e,he,ha⟩ := ih hw'
    let x := fun i => rem (w i 0) (e i)
    have hr : Approx R x (fun i => w i 0) := by
      apply remove (hw.bounded 0) (fun j => (ha j).left)
      intro j
      apply Approx.flat
      apply (inner_close (ha j) (Approx.refl (hw.bounded 0))).trans
      simpa using hw j.succ 0
    have hn := (inner_close hr hr).trans (hw.unit 0)
    refine ⟨fun i => Fin.cons (normalize (x i)) (e i),?_,?_⟩
    · exact (he.and (near_one (near_norm hn))).mono fun _ hi => insert hi.1 hi.2
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (near_unit hn).trans hr
      | succ j => simpa only [Fin.cons_succ] using ha j

lemma rank_le {w : ι → Fin k → E m} (hw : Near R w) :
    ∀ᶠ _i in R.l, k ≤ m := by
  obtain ⟨_,he,_⟩ := rectify hw
  exact he.mono fun _ hi => by
    simpa only [Fintype.card_fin,finrank_euclideanSpace_fin] using
      hi.linearIndependent.fintype_card_le_finrank

end Corner.AlmostFrame
