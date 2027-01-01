module
public import Resonant.FirstTrace.Uniform

@[expose] public noncomputable section
namespace Corner.FirstTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ℝ → X → Y}
    {x : X} {D : Set X} {w₀ : X → Y} {M : ℝ × X → ℝ} {F₁ : ℝ → X → ℝ} {j : ℕ}
    {u₀ : X → ℝ}

def jet (f : ℝ → X → Y) (k : ℕ) (a : ℝ) := iteratedFDeriv ℝ k (f a)

lemma regular {r : ℕ∞ω} (h : ContDiffAt ℝ (r+k) (Function.uncurry f) (a,x)) :
    ContDiffAt ℝ r (Function.uncurry (jet f k)) (a,x) := by
  induction k generalizing r with
  | zero =>
    rw [Nat.cast_zero,add_zero] at h
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.contDiffAt.comp (a,x) h
  | succ k ih =>
    rw [Nat.cast_succ,add_comm (k:ℕ∞ω),← add_assoc] at h
    have hg : ContDiffAt ℝ (r+1)
        (Function.uncurry (fun z : ℝ × X => jet f k z.1)) ((a,x),x) :=
      (ih h).comp (f := fun z : (ℝ × X) × X => (z.1.1,z.2)) ((a,x),x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := hg.fderiv (g := Prod.snd) (m := r) contDiffAt_snd le_rfl
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) Y).symm.contDiff.contDiffAt.comp
      (a,x) hd

lemma smooth (k : ℕ) (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (jet f k)) (a,x) := by
  apply regular
  have he : (∞ + (k : ℕ∞ω)) = ∞ := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← add_assoc,ih]; simp
  rwa [he]

lemma section_smooth {r : ℕ∞ω} (h : ContDiffAt ℝ r (Function.uncurry f) (a,x)) :
    ContDiffAt ℝ r (f a) x :=
  h.comp (f := fun z => (a,z)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma speed_smooth {r : ℕ∞ω} (h : ContDiffAt ℝ (r+1) (Function.uncurry f) (0,x)) :
    ContDiffAt ℝ r (speed f) x := by
  have h₁ : ContDiffAt ℝ (r+1) (Function.uncurry (fun y : X => fun a => f a y)) (x,0) :=
    h.comp (f := fun z : X × ℝ => (z.2,z.1)) (x,0) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (h₁.fderiv (g := fun _ => 0) contDiffAt_const le_rfl).clm_apply contDiffAt_const

lemma tensor (h : ContDiffAt ℝ (k:ℕ∞ω) (Function.uncurry F₁) (a,x)) (v : Fin k → X) :
    jet F₁ k a x v =
      iteratedFDeriv ℝ k (Function.uncurry F₁) (a,x) (fun j => (0,v j)) := by
  induction k generalizing x with
  | zero => rw [jet,iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply]; rfl
  | succ k ih =>
    have ha := (section_smooth h).differentiableAt_iteratedFDeriv (m := k)
      (by exact_mod_cast Nat.lt_succ_self k)
    have hd := h.differentiableAt_iteratedFDeriv (m := k)
      (by exact_mod_cast Nat.lt_succ_self k)
    rw [jet,ha.iteratedFDeriv_succ_apply_left',hd.iteratedFDeriv_succ_apply_left']
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × X) ℝ
      (fun i => (0,Fin.tail v i))
    have ht := L.differentiableAt.comp (a,x) hd
    refine Eq.trans ?_ (NormalODE.in_snd ht (v 0)).symm
    apply DFunLike.congr_fun
    apply EventuallyEq.fderiv_eq
    have hc : ContinuousAt (fun y => (a,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (h.eventually (by simp))] with y hy
    exact ih (hy.of_le (by simp)) (Fin.tail v)



def component (f : ℝ → X → ℝ) (v : Fin k → X) (z : ℝ × X) := jet f k z.1 z.2 v

lemma differentiate (h : ContDiffAt ℝ (↑(k+1)) (Function.uncurry F₁) (0,x)) (v : Fin k → X) :
    deriv (fun a => jet F₁ k a x v) 0 = iteratedFDeriv ℝ k (speed F₁) x v := by
  induction k generalizing x with
  | zero =>
    simp only [jet,iteratedFDeriv_zero_apply]
    rfl
  | succ k ih =>
    have ht : ContDiffAt ℝ 2 (component F₁ (Fin.tail v)) (0,x) := by
      have he : (↑(k+1+1) : ℕ∞ω) = 2+k := by push_cast; ring
      rw [he] at h
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) ℝ
        (Fin.tail v)).contDiff.contDiffAt.comp (0,x) (regular h)
    have hs := speed_smooth (r := ↑(k+1)) (f := F₁) (x := x) (by rwa [Nat.cast_succ] at h)
    have he := hs.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    rw [he.iteratedFDeriv_succ_apply_left']
    have hl : (fun a => jet F₁ (k+1) a x v) =ᶠ[𝓝 (0:ℝ)]
        fun a => fderiv ℝ (fun y => component F₁ (Fin.tail v) (a,y)) x (v 0) := by
      have hc : ContinuousAt (fun a => (a,x)) (0:ℝ) := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.eventually (h.eventually (by simp))] with a ha
      have hd := (section_smooth ha).differentiableAt_iteratedFDeriv (m := k)
        (by exact_mod_cast (show k < k+1+1 by omega))
      exact hd.iteratedFDeriv_succ_apply_left'
    rw [hl.deriv_eq]
    refine (NormalODE.mixed_symm ht 1 (v 0)).symm.trans ?_
    apply DFunLike.congr_fun
    apply EventuallyEq.fderiv_eq
    have hc : ContinuousAt (fun y => ((0:ℝ),y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (h.eventually (by simp))] with y hy
    exact ih (hy.of_le (by simp)) (Fin.tail v)

lemma exchange (h : ContDiffAt ℝ ∞ (Function.uncurry F₁) (0,x)) (k : ℕ) :
    speed (jet F₁ k) x = iteratedFDeriv ℝ k (speed F₁) x := by
  have hs := ((smooth k h).comp (f := fun a => (a,x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  ext v
  have h₁ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) ℝ v).hasFDerivAt.comp_hasDerivAt
    0 hs.hasDerivAt
  exact h₁.deriv.symm.trans (differentiate (h.of_le (by simp)) v)


end Corner.FirstTrace
