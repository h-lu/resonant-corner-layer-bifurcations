module
public import Resonant.AxisPlanes.Derivative

@[expose] public noncomputable section
namespace Corner.AxisPlanes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def plane3 : PairAxes.Three := standard 1 2

def inc (D : PairAxes.Two) (θ : E 1) : E 3 →L[ℝ] E 4 :=
  join D ((normal θ).comp plane3.fst) plane3.snd

def proj (D : PairAxes.Two) (θ : E 1) : E 4 →L[ℝ] E 3 :=
  join plane3 ((CircleNormal.proj θ).comp D.fst) D.snd

lemma inc_apply (D : PairAxes.Two) (θ : E 1) (v : E 3) :
    inc D θ v = D.join (normal θ (plane3.fst v)) (plane3.snd v) := rfl

lemma proj_apply (D : PairAxes.Two) (θ : E 1) (x : E 4) :
    proj D θ x = plane3.join (CircleNormal.proj θ (D.fst x)) (D.snd x) := rfl

lemma inc_smooth (D : PairAxes.Two) :
    ContDiff ℝ ∞ (fun p : E 1 × E 3 => inc D p.1 p.2) := by
  simp only [inc_apply]
  apply smooth_join
  · exact (CircleNormal.circle 0).si.comp (f := fun p : E 1 × E 3 => (p.1,plane3.fst p.2))
      (contDiff_fst.prodMk (plane3.fst.contDiff.comp contDiff_snd))
  exact plane3.snd.contDiff.comp contDiff_snd

lemma proj_smooth (D : PairAxes.Two) :
    ContDiff ℝ ∞ (fun p : E 1 × E 4 => proj D p.1 p.2) := by
  simp only [proj_apply]
  apply smooth_join
  · exact (CircleNormal.circle 0).sp.comp (f := fun p : E 1 × E 4 => (p.1,D.fst p.2))
      (contDiff_fst.prodMk (D.fst.contDiff.comp contDiff_snd))
  exact D.snd.contDiff.comp contDiff_snd

def family (D : PairAxes.Two) (R : ℝ) : PhaseFiber.Family 4 1 3 where
  center θ := D.join (R • dir θ) 0
  inc := inc D
  proj := proj D
  iso θ v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inc_apply,D.norm_join,isometry,plane3.norm_sq v]
  dual θ x v := by
    rw [inc_apply,proj_apply,plane3.inner_join,inner_join,CircleNormal.pair]
  sc := smooth_join D ((contDiff_const (c := R)).smul CircleFrame.smooth) contDiff_const
  si := inc_smooth D
  sp := proj_smooth D
  pc i θ := by simp only [shift_eq,periodic θ]
  pi i θ := by rw [shift_eq,inc,normal,periodic,inc,normal]
  pp i θ := by rw [shift_eq,proj,CircleNormal.proj,periodic,proj,CircleNormal.proj]

lemma point (D : PairAxes.Two) (R : ℝ) (θ : E 1) (v : E 3) :
    (family D R).point θ v =
      D.join ((CircleNormal.circle R).point θ (plane3.fst v)) (plane3.snd v) := by
  change D.join (R • dir θ) 0 + inc D θ v = _
  rw [inc_apply,add,zero_add]
  rfl

end Corner.AxisPlanes
