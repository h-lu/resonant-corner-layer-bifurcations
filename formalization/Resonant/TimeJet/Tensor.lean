module
public import Resonant.TimeJet.Interior

@[expose] public noncomputable section
namespace Corner.TimeJet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}
variable {M : ℝ × X → ℝ} {x : X} {l : ℕ} {W : ℝ → ℝ × X → ℝ} {φ : X → ℝ}

def sectionJet (M : ℝ × X → ℝ) (l : ℕ) (t : ℝ) (x : X) :=
  iteratedDeriv l (fun s => M (s,x)) t

def inputs (l : ℕ) : {k : ℕ} → (Fin k → X) → Fin (l+k) → ℝ × X
  | 0, _ => fun _ => (1,0)
  | _k+1, w => Fin.cons (0,w 0) (inputs l (Fin.tail w))

omit [NormedSpace ℝ X] in
lemma input_norm (l : ℕ) (y : Fin k → X) :
    ∏ j, ‖inputs l y j‖ = ∏ j, ‖y j‖ := by
  induction k with
  | zero => simp [inputs,Prod.norm_def]
  | succ k ih =>
    change (∏ j : Fin ((l+k)+1), ‖Fin.cons (α := fun _ => ℝ × X) ((0:ℝ),y 0) (inputs l (Fin.tail y)) j‖) = _
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ih]
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    rfl

lemma time_reg (h : ContDiffAt ℝ (↑(l+k)) M (t,x)) :
    ContDiffAt ℝ (k:ℕ∞ω) (sectionJet M l t) x := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => ℝ × X) ℝ (fun _ => (1,0))
  have h₁ := (h.iteratedFDeriv_right (i := l) (m := k) (by simp [add_comm])).comp
    (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  apply (L.contDiff.contDiffAt.comp x h₁).congr_of_eventuallyEq
  have hc : ContinuousAt (fun y => (t,y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (h.eventually (by generalize l+k = j; simp))] with y hy
  exact along (F := M) (γ := fun s => (s,y)) (t := t)
    (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)) (hy.of_le (by exact_mod_cast (Nat.le_add_right l k)))

lemma read_jet (h : ContDiffAt ℝ (↑(l+k)) M (t,x)) (y : Fin k → X) :
    iteratedFDeriv ℝ k (sectionJet M l t) x y =
      iteratedFDeriv ℝ (l+k) M (t,x) (inputs l y) := by
  induction k generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    exact along (F := M) (γ := fun s => (s,x)) (t := t)
      (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)) h
  | succ k ih =>
    have hh := h.of_le (show (↑(l+k) : ℕ∞ω) ≤ ↑(l+(k+1)) by exact_mod_cast (Nat.le_succ (l+k)))
    have ha := (time_reg h).differentiableAt_iteratedFDeriv (m := k)
      (by exact_mod_cast Nat.lt_succ_self k)
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) ℝ (Fin.tail y)
    have he := A.comp_hasFDerivAt ha.hasFDerivAt
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l+k) => ℝ × X) ℝ (inputs l (Fin.tail y))
    have hd := h.differentiableAt_iteratedFDeriv (m := l+k)
      (by exact_mod_cast Nat.lt_succ_self (l+k))
    have hg := L.comp_hasFDerivAt (hd.hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
    have hc : ContinuousAt (fun u => (t,u)) x := continuousAt_const.prodMk continuousAt_id
    have eq := he.unique (hg.congr_of_eventuallyEq
      ((hc.eventually (hh.eventually (by generalize l+k = j; simp))).mono fun _ hi => ih hi (Fin.tail y)))
    rw [inputs,iteratedFDeriv_succ_apply_left]
    change _ = iteratedFDeriv ℝ ((l+k)+1) M (t,x) _
    rw [iteratedFDeriv_succ_apply_left,
      Fin.cons_zero,Fin.tail_cons]
    exact DFunLike.congr_fun eq (y 0)



lemma variation_bound {I : Set (ℝ × X)} (hs : ∀ᶠ a in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (W a) (t,x))
    (hb : FirstJet I W (l+k) C) (hx : (t,x) ∈ I)
    (hv : HasDerivAt (fun a => iteratedFDeriv ℝ k (sectionJet (W a) l t) x)
      (iteratedFDeriv ℝ k φ x) 0) :
    ‖iteratedFDeriv ℝ k φ x‖ ≤ C := by
  obtain ⟨w,hw,hc⟩ := hb
  have hc' := (hc _ hx).2
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans hc') fun y => ?_
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) ℝ y
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (l+k) => ℝ × X) ℝ (inputs l y)
  have h₁ := A.hasFDerivAt.comp_hasDerivAt 0 hv
  have h₂ := L.hasFDerivAt.comp_hasDerivAt 0 (hw.1 _ hx)
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (hs.mono fun _ ha => read_jet (l := l) (ha.of_le (by generalize l+k = j; simp)) y))
  change iteratedFDeriv ℝ k φ x y = w (t,x) (inputs l y) at he
  rw [he,← input_norm l y]
  exact ((w (t,x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hc' (by positivity))


end Corner.TimeJet
