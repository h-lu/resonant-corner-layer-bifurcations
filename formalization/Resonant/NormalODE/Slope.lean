module
public import Resonant.NormalODE.Evaluation
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


/-- Recover the first derivative on a fixed interval, avoiding
any choice of integration constants depending on the parameters. -/
lemma slope_eq (h : ContDiff ℝ 2 u) (s : ℝ) :
    deriv u s = u (s+1) - u s -
      ∫ r in (0:ℝ)..1, (1-r) * iteratedDeriv 2 u (s+r) := by
  have hd := (show ContDiff ℝ (1+1) u from h).deriv'
  have h₁ (r : ℝ) : HasDerivAt (fun r => u (s+r)) (deriv u (s+r)) r := by
    simpa [Function.comp_def] using! (((h.differentiable (by decide)) (s+r)).hasDerivAt.comp r
      ((hasDerivAt_id' r).const_add s))
  have h₂ (r : ℝ) :
      HasDerivAt (fun r => deriv u (s+r)) (iteratedDeriv 2 u (s+r)) r := by
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using!
      (((hd.differentiable (by decide)) (s+r)).hasDerivAt.comp r ((hasDerivAt_id' r).const_add s))
  have h₀ (r : ℝ) : HasDerivAt (fun r => 1-r) (-1) r := (hasDerivAt_id' r).const_sub 1
  have hi : IntervalIntegrable (fun r => deriv u (s+r)) volume 0 1 :=
    (hd.continuous.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun r => iteratedDeriv 2 u (s+r)) volume 0 1 :=
    ((h.continuous_iteratedDeriv 2 (by norm_num)).comp
      (continuous_const.add continuous_id')).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => -1) (fun r _ => h₀ r) (fun r _ => h₂ r) intervalIntegrable_const hj]
  simp only [sub_self,zero_mul,sub_zero,add_zero,one_mul,neg_one_mul,
    intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => h₁ r) hi]
  ring

def Joint (O : Set X) (F : X → Line) (k : ℕ) :=
  ContDiffOn ℝ k (Function.uncurry F) (O ×ˢ univ)

lemma Joint.at_pair (h : Joint O F k) (ho : IsOpen O) (hx : x ∈ O) (s : ℝ) :
    ContDiffAt ℝ k (Function.uncurry F) (x,s) :=
  ContDiffOn.contDiffAt h ((ho.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)

lemma Joint.slope (h : Joint O U k) (ho : IsOpen O) (h2 : Joint O (rd U 2) k)
    (hs : ∀ x ∈ O, ContDiff ℝ 2 (U x)) : Joint O (fun x => deriv (U x)) k := by
  let W := O ×ˢ (univ : Set ℝ)
  let P := fun z : (X × ℝ) × ℝ => (z.1.1,z.1.2+z.2)
  have hp : ContDiffOn ℝ k P (W ×ˢ univ) :=
    contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.add contDiffOn_snd)
  have hR : ContDiffOn ℝ k (Function.uncurry (rd U 2) ∘ P) (W ×ˢ univ) :=
    ContDiffOn.comp h2 hp fun _ hz => ⟨hz.1.1,trivial⟩
  have hw : IsOpen W := ho.prod isOpen_univ
  let I := Icc (0:ℝ) 1
  have hi : Integrable (fun r : I => 1-r.val) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun r : ℝ => 1-r) I volume from
        (continuous_const.sub continuous_id').integrableOn_Icc)
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k) (U := W) hi
    continuous_subtype_val (hw.prod isOpen_univ) hR (fun _ h _ => ⟨h,trivial⟩)
  have hg : ContDiffOn ℝ k (fun z => U z.1 (z.2+1)) W :=
    ContDiffOn.comp h (f := fun z : X × ℝ => (z.1,z.2+1))
      (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const)) (fun _ hz => ⟨hz.1,trivial⟩)
  apply ((hg.sub h).sub hm).congr
  rintro ⟨x,s⟩ ⟨hx,_⟩
  change deriv (U x) s = U x (s+1) - U x s -
    ∫ r : I, (1-(r:ℝ)) * iteratedDeriv 2 (U x) (s+r)
  rw [slope_eq (hs x hx),intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← integral_subtype measurableSet_Icc]

end Corner.NormalODE
