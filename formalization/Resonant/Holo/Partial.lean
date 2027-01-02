module
public import Corner.Cluster
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : X} {y : Y} {s : Set X} {f : X × Y → V}

def left (f : X × Y → V) (p : X × Y) :=
  fderiv ℝ (fun u => f (u,p.2)) p.1

lemma left_eq (h : DifferentiableAt ℝ f (x,y)) :
    left f (x,y) = (fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inl ℝ X Y) :=
  (h.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

lemma left_smooth (h : ContDiffAt ℝ ∞ f (x,y)) :
    ContDiffAt ℝ ∞ (left f) (x,y) := by
  have ha : ∀ᶠ p in 𝓝 (x,y), DifferentiableAt ℝ f p :=
    ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hp => hp.differentiableAt one_ne_zero
  apply ((h.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ X Y))).congr_of_eventuallyEq
  exact ha.mono fun _ hi => left_eq hi

def jets (l : ℕ) (f : X × Y → V) (p : X × Y) :=
  iteratedFDeriv ℝ l (fun u => f (u,p.2)) p.1

lemma jets_smooth (h : ContDiffAt ℝ ∞ f (x,y)) (l : ℕ) :
    ContDiffAt ℝ ∞ (jets l f) (x,y) := by
  induction l with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X V).symm.contDiff.contDiffAt.comp _ h
  | succ l ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l+1) => X) V).symm.contDiff.contDiffAt.comp
      _ (left_smooth ih)

def time (j : ℕ) (g : ℝ × Y → V) (p : ℝ × Y) :=
  iteratedDeriv j (fun u => g (u,p.2)) p.1

lemma time_smooth {g : ℝ × Y → V} {t : ℝ} (h : ContDiffAt ℝ ∞ g (t,y)) (j : ℕ) :
    ContDiffAt ℝ ∞ (time j g) (t,y) := by
  induction j with
  | zero =>
    have he : time 0 g = g := by funext p; simp [time]
    exact he.symm ▸ h
  | succ j ih =>
    have he : time (j+1) g = fun p => left (time j g) p 1 := by
      funext p
      rw [time,iteratedDeriv_succ]
      rfl
    rw [he]
    exact (left_smooth ih).clm_apply contDiffAt_const


end Corner.Holo
