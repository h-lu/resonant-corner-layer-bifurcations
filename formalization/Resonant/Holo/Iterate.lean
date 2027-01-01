module
public import Resonant.Holo.CR
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric Complex
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x : X} {z : ℂ} {s : Set X} {f : X × ℂ → V}

lemma time_cr {t : ℝ} {D : Set ℝ} {g : ℝ × ℂ → V} (hu : UniqueDiffOn ℝ D) (ht : t ∈ D)
    (hs : ∀ u ∈ D, ContDiffAt ℝ ∞ g (u,z))
    (hd : ∀ u ∈ D, DifferentiableAt ℂ (fun a => g (u,a)) z) (j : ℕ) :
    DifferentiableAt ℂ (fun a => iteratedDeriv j (fun u => g (u,a)) t) z := by
  induction j generalizing t with
  | zero => simpa using hd t ht
  | succ j ih =>
    have hh := cr_step (f := time j g) hu ht (fun u h => time_smooth (hs u h) j)
      (fun u h => ih h) 1
    simp only [iteratedDeriv_succ]
    exact hh

lemma jets_cr (hu : UniqueDiffOn ℝ s) (hx : x ∈ s) (ho : Set ℂ) (hz : ho ∈ 𝓝 z)
    (hs : ∀ u ∈ s, ∀ a ∈ ho, ContDiffAt ℝ ∞ f (u,a))
    (hd : ∀ u ∈ s, DifferentiableAt ℂ (fun a => f (u,a)) z)
    {l : ℕ} (m : Fin l → X) :
    DifferentiableAt ℂ (fun a => iteratedFDeriv ℝ l (fun u => f (u,a)) x m) z := by
  induction l generalizing x with
  | zero => exact hd _ hx
  | succ l ih =>
    let g := fun p => jets l f p (Fin.tail m)
    have hg : ∀ u ∈ s, ContDiffAt ℝ ∞ g (u,z) :=
      fun u h => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => X) V
        (Fin.tail m)).contDiff.contDiffAt.comp _ (jets_smooth (hs _ h _ (mem_of_mem_nhds hz)) l)
    apply (cr_step hu hx hg (fun _ h => ih h _) (m 0)).congr_of_eventuallyEq
    filter_upwards [hz] with a ha
    have h : ContDiffAt ℝ ∞ (fun u => f (u,a)) x :=
      (hs _ hx a ha).comp x (f := fun u => (u,a)) (by fun_prop)
    have hD := (h.iteratedFDeriv_right (i := l) (m := ∞) (by simp)).differentiableAt (by simp)
    exact hD.iteratedFDeriv_succ_apply_left'


end Corner.Holo
