module
public import Resonant.Zoom.Core

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



def slots (d : Data N) (f : Field N) (n : ℕ) (x : E N) :
    EuclideanSpace ℝ (Fin n → Fin N) :=
  WithLp.toLp 2 fun I => cov d f n x (fun j => standard (I j))

lemma cov_eq (d : Data N) (f : Field N) (n : ℕ) (x : E N) :
    covNorm d f n x = ‖slots d f n x‖ := by
  simp only [EuclideanSpace.norm_eq,slots,Real.norm_eq_abs,sq_abs]
  rfl

lemma cov_times (d : Data N) (ρ : ℝ) (f : Field N) (j) (x : E N) (v : Fin j → E N) :
    cov d (fun z => ρ*f z) j x v = ρ * cov d f j x v := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [cov,ih,fd_mul,smul_apply,smul_eq_mul]

lemma norm_times (d : Data N) (ρ : ℝ) (f : Field N) (j) (x : E N) :
    covNorm d (fun z => ρ*f z) j x = |ρ| * covNorm d f j x := by
  have he : slots d (fun z => ρ*f z) j x = ρ • slots d f j x := by
    ext I
    exact cov_times d ρ f j x _
  rw [cov_eq,cov_eq,he,norm_smul,Real.norm_eq_abs]

lemma slots_minus (hd : Geometry d) (hy : y ∈ d.surface) (hf : Around y f) (hg : Around y g) (n) :
    slots d (f-g) n y = slots d f n y - slots d g n y := by
  ext I
  exact cov_minus (around_normal hd hy) hf hg n _

lemma cov_triangle (hd : Geometry d) (hy : y ∈ d.surface) (hf : Around y f) (hg : Around y g) (n) :
    covNorm d f n y ≤ covNorm d (f-g) n y + covNorm d g n y := by
  simp only [cov_eq,slots_minus hd hy hf hg]
  exact norm_le_norm_sub_add _ _

lemma norm_minus (hd : Geometry d) (hy : y ∈ d.surface) (hf : Around y f) (hg : Around y g) (n) :
    covNorm d (f-g) n y ≤ covNorm d f n y + covNorm d g n y := by
  simp only [cov_eq,slots_minus hd hy hf hg]
  exact norm_sub_le _ _

lemma cov_limit (hd : Geometry d) (hy : y ∈ d.surface) (ha : Tendsto a l (𝓝 y))
    (hg : ∀ k, Germ l a y k A f) (n : ℕ) :
    Tendsto (fun i => covNorm d (A i) n (a i)) l (𝓝 (covNorm d f n y)) := by
  have hp : Projecting l a y (fun _ => Function.uncurry (project d))
      (Function.uncurry (project d)) := fun b z ht _ =>
    Germ.fixed (ha.prodMk_nhds ht)
      ((ha.eventually (around_normal hd hy)).mono fun _ h => project_smooth h _)
      (project_smooth (normal_inf hd hy) z)
  unfold covNorm
  apply Tendsto.sqrt
  apply tendsto_finsetSum
  intro I _
  have ht := (ten_germ ha hp hg (tendsto_const_nhds (x := fun j : Fin n =>
    EuclideanSpace.single (I j) (1:ℝ))) 0).val
  simp only [ten_cov] at ht
  exact ht.pow 2

lemma core_bound (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (j : ℕ) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ s, covNorm d (core v d D' s) j y ≤ C := by
  by_contra! h
  choose a ha c hc using fun n : ℕ => h (n+1) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y,hy,ht⟩ := cluster (U := U) hd.2.2.2.2.2.1 (Eventually.of_forall ha)
  obtain ⟨f,hf⟩ := core_germ hd hv hD ht hy c
  obtain ⟨C,hC⟩ := limited (cov_limit hd hy ht hf j)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
  obtain ⟨i,hi,he⟩ := (hC.and (hn.eventually (eventually_ge_atTop C))).exists
  exact (hc i).not_ge ((le_abs_self _).trans (hi.trans (he.trans (by linarith))))


end Corner.Zoom

