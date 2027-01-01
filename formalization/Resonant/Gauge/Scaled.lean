module
public import Resonant.Gauge.Dilate

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


variable {u b : ι → ℝ}

/-- The width used to resolve a symbol grows with the absolute fast coordinate. -/
lemma Growth.scaled [CompleteSpace X] (h : Growth a m W) (he : Extends a W)
    (hu : ∀ i, (1+|u i|)*b i = u i) :
    Weighted (fun i => br m (u i)) (fun i => (a i,b i))
      (fun i => blow (1+|u i|) (W i)) := by
  refine ⟨fun _ => br_pos ..,fun i => (h.smooth i).blow_at _ _,fun k => ?_⟩
  induction k generalizing m W with
  | zero =>
    obtain ⟨C,hC,hb⟩ := (h.weight 0 u).value
    exact ⟨C,hC,fun i => by
      simpa only [norm_iteratedFDeriv_zero,blow,hu,rd_zero,Nat.cast_zero,sub_zero] using hb i⟩
  | succ k ih =>
    refine assemble (fun _ => br_pos ..) (fun i => (h.smooth i).blow_at _ _) ?_
    intro e
    obtain ⟨C,hC,hc⟩ := ih (h.dir he e.1) (he.dir _)
    obtain ⟨D,hD,hd⟩ := ih h.line (he.line 1)
    refine ⟨C+‖e.2‖*D,by positivity,fun i => ?_⟩
    obtain ⟨O,ho,ha,hr⟩ := he i
    let r := 1+|u i|
    have hp : 0 < r := by unfold r; positivity
    have h₁ := ((h.dir he e.1).smooth i).blow_at r (b i)
    have h₂ := (h.line.smooth i).blow_at r (b i)
    have eq : (fun z => fderiv ℝ (blow r (W i)) z e) =ᶠ[𝓝 (a i,b i)]
        blow r (pd (W i) e.1) + (r*e.2) • blow r (rd (W i) 1) := by
      filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (a i,b i)).eventually
        (ho.eventually_mem ha)] with z hz
      exact blow_dir hr hz r z.2 e
    have h₃ : ContDiffAt ℝ ∞ ((r*e.2) • blow r (rd (W i) 1)) (a i,b i) := contDiffAt_const.smul h₂
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_add_apply (h₁.of_le (by simp))
      (h₃.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul C,iteratedFDeriv_const_smul_apply (h₂.of_le (by simp)),norm_smul,norm_mul,
      Real.norm_of_nonneg hp.le]
    refine add_le_add (hc i) ((mul_le_mul_of_nonneg_left (hd i) (by positivity)).trans_eq ?_)
    change r*‖e.2‖*(D*r^(m-1)) = ‖e.2‖*D*r^m
    rw [show r^m = r*r^(m-1) by conv_lhs => rw [show m = 1+(m-1) by omega,zpow_add₀ hp.ne',zpow_one]]
    ring

lemma Growth.sample [CompleteSpace X] {F : ι → Y → X} {G : ι → Y → ℝ} {y : ι → Y}
    (h : Growth (fun i => F i (y i)) m W) (he : Extends (fun i => F i (y i)) W)
    (hf : Tame y F) (hg : Tame y (fun i z => G i z / (1+|G i (y i)|))) :
    Weighted (fun i => br m (G i (y i))) y (fun i z => W i (F i z) (G i z)) := by
  have hs := h.scaled (u := fun i => G i (y i))
    (b := fun i => G i (y i)/(1+|G i (y i)|)) he (fun _ => mul_div_cancel₀ _ (by positivity))
  exact (hs.comp (F := fun i z => (F i z,G i z / (1+|G i (y i)|))) (a := y) (hf.pair hg)).congr fun i => .of_forall fun z =>
    congrArg (W i (F i z)) (mul_div_cancel₀ (G i z) (by positivity : (1+|G i (y i)|) ≠ 0)).symm

end Corner.Gauge
