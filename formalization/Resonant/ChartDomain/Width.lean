module
public import Resonant.TubeChart.Discrepancy

@[expose] public noncomputable section
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}


structure Width (δ : Data N) (Y : ℝ → ℝ → E N) (M : Cylinder) (β : Field N)
    (ε : ℝ) : Prop extends Layout δ Y M where
  geom : Geometry δ
  pos : 0 < ε
  lt : ε < δ.r₀
  bounds : ∀ t : ℝ, |t| ≤ ε → ∀ x, 0 < M.b t x ∧ 0 < M.c t x
  weights : ∀ p : Slot, |p.1| ≤ ε → β (tube δ Y p) = M.b p.1 p.2.1

lemma small (H : Strip.Frame M) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < M.b t x ∧ 0 < M.c t x := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc 0 period, 0 < M.b t x ∧ 0 < M.c t x := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro x _
    have hb : 0 < Function.uncurry M.b (0,x) := by simp [Strip.Frame.zero_b,H.pos]
    have hc : 0 < Function.uncurry M.c (0,x) := by simp [H.zero_c]
    exact (H.bs.continuous.continuousAt.eventually (lt_mem_nhds hb)).and
      ((H.cs hc).continuousAt.eventually (lt_mem_nhds hc))
  filter_upwards [he] with t ht x
  have hp : Function.Periodic (fun x => 0 < M.b t x ∧ 0 < M.c t x) period := by
    intro z
    simp only [H.bp _ z,H.cp _ z]
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ Meridian.positive x
  exact Eq.mpr hxy (ht y (Ico_subset_Icc_self hy))

theorem widths (A : Assembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε > 0, ε < δ.r₀ ∧ ∀ j, Width δ (P₀ j) (𝓜 j) β ε := by
  obtain ⟨η,hη,hh⟩ := A.weight.2.2
  have he := eventually_all.mpr fun j => small (A.sector j).frame
  obtain ⟨ε,hε,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {t : ℝ | |t| < η ∧ ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x} ∈ 𝓝 (0:ℝ)
      from (continuous_abs.continuousAt.eventually (gt_mem_nhds
        (show |(0:ℝ)| < η by simpa using hη.1))).and he)
  have hb (t : ℝ) (ht : |t| ≤ ε) : |t| < η ∧ ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x :=
    hw (by simpa [Metric.mem_closedBall,Real.dist_eq] using ht)
  have hl := ((le_abs_self ε).trans_lt (hb ε (abs_of_pos hε).le).1).trans hη.2
  exact ⟨ε,hε,hl,fun j => ⟨(A.sector j).toLayout,A.geometry,hε,hl,fun t ht => (hb t ht).2 j,
    fun p hp => hh j _ _ _ (hb p.1 hp).1⟩⟩

lemma Width.reg (H : Width δ Y M β ε) (hp : |p.1| ≤ ε) :
    OrthogonalTube.Regular M (tube δ Y) p :=
  H.regular _ (H.bounds _ hp _).1 (H.bounds _ hp _).2

lemma Width.interior (H : Width δ Y M β ε) (hp : |p.1| ≤ ε) : tube δ Y p ∈ δ.Ω :=
  Zoom.in_tube H.geom (H.mem _ _) (hp.trans_lt H.lt)

lemma Width.unit (H : Width δ Y M β ε) (ht : |t| ≤ ε) (x) : 0 < M.U t x :=
  (H.frame.uc (p := (t,x)) (H.bounds _ ht _).1 (H.bounds _ ht _).2).1


end Corner.ChartDomain
