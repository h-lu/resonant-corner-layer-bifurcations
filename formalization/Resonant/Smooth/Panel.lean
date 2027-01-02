module
public import Resonant.Smooth.Curve

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
open Corner Folds Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 360000
variable {N n : ℕ} {P : Base N} {x a e : E N}
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {I : Opens Y} {t : Y} {u v : Y → X P} {L : A →L[ℝ] X P}


omit [FiniteDimensional ℝ Y] in
/-- Lift a derivative to a closed subspace by testing the derivative on lines. -/
lemma sub_fderiv {U : Submodule ℝ A} (hc : IsClosed (U : Set A)) {w : Y → U}
    (h : DifferentiableAt ℝ (fun s => (w s : A)) t) :
    DifferentiableAt ℝ w t ∧ ∀ y, (↑(fderiv ℝ w t y) : A) =
      fderiv ℝ (fun s => (w s : A)) t y := by
  let T := fderiv ℝ (fun s => (w s : A)) t
  have hm (y : Y) : T y ∈ U := by
    have he : HasDerivAt (fun r : ℝ => t + r • y) y 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add t)
    have hh : HasDerivAt (fun r : ℝ => (w (t + r • y) : A)) (T y) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun s => (w s : A)) (l' := T) 0
        (by simpa [T] using h.hasFDerivAt) he
    exact hc.mem_of_tendsto hh.tendsto_slope_zero (Eventually.of_forall fun r =>
      U.smul_mem _ (U.sub_mem (w _).property (w _).property))
  have hd : HasFDerivAt w (T.codRestrict U hm) t := by
    apply HasFDerivAt.of_isLittleO
    exact Asymptotics.IsLittleO.of_bound fun ε hε => h.hasFDerivAt.isLittleO.bound hε
  exact ⟨hd.differentiableAt,fun y => by rw [hd.fderiv]; rfl⟩

lemma sub_panel {U : Submodule ℝ A} (hc : IsClosed (U : Set A)) (w : Y → U)
    (h : ContDiffOn ℝ ∞ (fun s => (w s : A)) (I : Set Y)) : ContDiffOn ℝ ∞ w (I : Set Y) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => tendsto_subtype_rng.mpr (h.continuousOn _ hx)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen I.isOpen]
    have h' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := ∞) I.isOpen).mp
      (show ContDiffOn ℝ (∞+1) (fun s => (w s : A)) (I : Set Y) by simpa)
    have hd (x) (hx : x ∈ I) := sub_fderiv (w := w) hc
      (h'.1.differentiableAt (I.isOpen.mem_nhds hx))
    exact ⟨fun x hx => (hd x hx).1.differentiableWithinAt,by simp,
      contDiffOn_clm_apply.mpr fun y => ih _ ((contDiffOn_clm_apply.mp h'.2.2 y).congr
        fun x hx => (hd x hx).2 y)⟩

/-- Smooth dependence in the parameter, with n spatial derivatives on the closure. -/
def Panel (I : Opens Y) (P : Base N) : ℕ → (Y → X P) → Prop
  | 0, u => ContDiffOn ℝ ∞ u (I : Set Y)
  | k+1, u => ContDiffOn ℝ ∞ u (I : Set Y) ∧
    ∃ p : Fin N → Y → X P, (∀ t ∈ I, Grad (u t) (fun i => p i t)) ∧ ∀ i, Panel I P k (p i)

def Charts (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : Base N)
    (n : ℕ) (L : A →L[ℝ] X P) :=
  ∀ (I : Opens Y) u, Panel I P n u ↔ ∃ w, ContDiffOn ℝ ∞ w (I : Set Y) ∧ ∀ t ∈ I, L (w t) = u t


omit [FiniteDimensional ℝ Y] in
lemma panelPost {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : A →L[ℝ] Z)
    {u : Y → A} (h : ContDiffOn ℝ ∞ u (I : Set Y)) :
    ContDiffOn ℝ ∞ (fun t => T (u t)) (I : Set Y) :=
  T.contDiff.comp_contDiffOn h

lemma Charts.next (hc : Charts Y P n L) : Charts (A := ↥(step L)) Y P (n+1) (fstL L) := by
  intro I u
  constructor
  · rintro ⟨hu,p,hp,hq⟩
    choose w hw he using fun i => (hc I _).mp (hq i)
    let W : Y → X P × (Fin N → A) := fun t => (u t,fun i => w i t)
    have hs : ContDiffOn ℝ ∞ W (I : Set Y) := hu.prodMk (contDiffOn_pi.mpr hw)
    have hm (t) (ht : t ∈ I) : W t ∈ step L := by
      change Grad (u t) (fun i => L (w i t))
      rw [show (fun i => L (w i t)) = fun i => p i t from funext fun i => he i t ht]
      exact hp t ht
    let G : Y → step L := fun t => if ht : t ∈ I then ⟨_,hm t ht⟩ else 0
    have he' (t) (ht : t ∈ I) : (G t).val = W t := by simp [G,ht]
    refine ⟨G,sub_panel (step_closed L) G (hs.congr (fun _ ht => he' _ ht)),fun t ht => ?_⟩
    exact congrArg Prod.fst (he' _ ht)
  · rintro ⟨w,hw,he⟩
    let p := fun i t => L ((w t).val.2 i)
    have h₁ : ContDiffOn ℝ ∞ (fun t => (w t).val) (I : Set Y) :=
      panelPost (A := ↥(step L)) (Z := X P × (Fin N → A)) (step L).subtypeL hw
    have h₂ : ContDiffOn ℝ ∞ (fun t => fstL L (w t)) (I : Set Y) :=
      panelPost (A := ↥(step L)) (Z := X P) (fstL L) hw
    refine ⟨h₂.congr (fun _ ht => (he _ ht).symm),
      p,fun t ht => ?_,fun i => (hc I (p i)).mpr
        ⟨fun t => (w t).val.2 i,contDiffOn_pi.mp h₁.snd i,fun _ _ => rfl⟩⟩
    rw [← he _ ht]
    exact (w t).property


lemma charts (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (P : Base N) (n : ℕ) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A),
      ∃ L : A →L[ℝ] X P, Models P n L ∧ Charts Y P n L := by
  induction n with
  | zero =>
    refine ⟨X P,inferInstance,inferInstance,inferInstance,ContinuousLinearMap.id ℝ _,
      ⟨fun _ _ h => h,fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩,?_⟩,?_⟩ <;>
      intro I u <;> constructor
    · exact fun h => ⟨u,h,fun _ _ => rfl⟩
    · rintro ⟨w,hw,he⟩
      exact hw.congr fun _ ht => (he _ ht).symm
    · exact fun h => ⟨u,h,fun _ _ => rfl⟩
    · rintro ⟨w,hw,he⟩
      exact hw.congr fun _ ht => (he _ ht).symm
  | succ n ih =>
    obtain ⟨A,h₁,h₂,h₃,L,h,hc⟩ := ih
    exact ⟨↥(step L),inferInstance,inferInstance,inferInstance,fstL L,h.next,Charts.next hc⟩

end Corner.Up
