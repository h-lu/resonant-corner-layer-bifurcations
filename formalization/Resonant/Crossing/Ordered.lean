module
public import Resonant.Crossing.Strict
public import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}

structure At (B : Base N) (U : Family N) (h : ℝ) : Prop where
  pos : 0 < h
  field : ClassicalField B.d (U h)
  smooth : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)

def Interval (B : Base N) (U : Family N) (ε : ℝ) := ∀ h ∈ Ioo 0 ε, At B U h

lemma interval (B : Base N) (hu : SmoothN B.d U) : ∃ ε > 0, Interval B U ε := by
  obtain ⟨ε,he,hv⟩ := (nhdsGT_basis 0).mem_iff.mp hu
  refine ⟨ε,he,fun h hh => ⟨hh.1,⟨fun x hx => ?_,(hv hh).1⟩,(hv hh).2⟩⟩
  exact (((hv hh).2 x hx).comp (f := fun x => (h,x)) x
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

def At.spectrum (hs : At B U h) : Resolution B h (U h) :=
  Classical.choice (resolution B hs.pos hs.field)

def level (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) :=
  if hs : At B U h then hs.spectrum.val i else 0
def potential (B : Base N) (U : Family N) (h : ℝ) : X B :=
  if hs : At B U h then pot (h^3) hs.spectrum.base else 0
def scalarPot (d : Data N) (U : Family N) : Family N :=
  fun t x => Z d U t x / t^2

lemma At.level (hs : At B U h) (i : ℕ) : Crossing.level B U i h = hs.spectrum.spec.val i :=
  dite_eq_left hs

lemma At.ordered (hs : At B U h) (i : ℕ) :
    Ordered B.d h (U h) (i+1) (Crossing.level B U i h) := by
  rw [hs.level i]
  exact hs.spectrum.spec.ordered hs.spectrum.modes
    (hs.spectrum.spec.ortho_fields hs.spectrum.rep) i

lemma At.occurs (hs : At B U h) (hl : Level B.d h (U h) a) :
    ∃ i, Crossing.level B U i h = a := by
  obtain ⟨φ,hφ⟩ := hl
  have hn : 1 ≤ (hs.spectrum.val ⁻¹' {a}).ncard :=
    (hs.spectrum.count bddAbove_singleton).2 ⟨fun _ => a,fun _ => φ,fun _ => ⟨rfl,hφ⟩,
      fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩
  obtain ⟨i,hi⟩ := (Set.ncard_pos (hs.spectrum.finite bddAbove_singleton)).mp hn
  exact ⟨i,(hs.level i).trans hi⟩

lemma At.potential (hs : At B U h) : Crossing.potential B U h = pot (h^3) hs.spectrum.base :=
  dite_eq_left hs

lemma At.eval (hs : At B U h) (x : B.d.closed) :
    scalarPot B.d U h x = Crossing.potential B U h x := by
  rw [hs.potential]
  exact pot_eval hs.pos hs.spectrum.base_eq x

lemma At.scalar_reg (hs : At B U h) (hx : x ∈ B.d.closed) :
    ContDiffAt ℝ 1 (Function.uncurry (scalarPot B.d U)) (h,x) := by
  have hu := hs.smooth _ hx
  have hp := (B.ok.mean_smooth _ hx).comp (f := Prod.snd) (h,x) contDiffAt_snd
  exact ((((contDiffAt_const.mul (hu.sub hp)).div contDiffAt_fst hs.pos.ne').div
    (contDiffAt_fst.pow 2) (pow_ne_zero 2 hs.pos.ne')).of_le (by simp))

lemma Interval.derivative (hs : Interval B U ε) (hh : h ∈ Ioo 0 ε) :
    ∃ p : X B, HasStrictDerivAt (potential B U) p h ∧
      ∀ x : B.d.closed, changeH (scalarPot B.d U) h x = p x :=
  strict_restrict (fun _ hx => (hs h hh).scalar_reg hx)
    ((isOpen_Ioo.eventually_mem hh).mono fun _ ht => (hs _ ht).eval)

def reduced (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) := level B U i h / h^2

lemma level_dist (hh : At B U h) (ht : At B U t) (i : ℕ) :
    dist (reduced B U i h) (reduced B U i t) ≤ dist (potential B U h) (potential B U t) := by
  rw [Real.dist_eq,reduced,reduced,hh.level,ht.level,hh.potential,ht.potential]
  exact minmax_dist hh.spectrum.spec ht.spectrum.spec hh.spectrum.base_eq ht.spectrum.base_eq i

lemma Interval.lip (hs : Interval B U ε) (i : ℕ) :
    LocallyLipschitzOn (Ioo 0 ε) (reduced B U i) := by
  intro h hh
  obtain ⟨p,hp,_⟩ := hs.derivative hh
  obtain ⟨K,A,ha,hk⟩ := hp.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨K,A ∩ Ioo 0 ε,inter_mem (mem_nhdsWithin_of_mem_nhds ha) self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  exact (level_dist (hs x hx.2) (hs y hy.2) i).trans (hk.dist_le_mul _ hx.1 _ hy.1)


lemma level_eq (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) :
    level B U i h = h^2 * reduced B U i h := by
  by_cases ht : At B U h
  · exact (mul_div_cancel₀ _ (pow_ne_zero 2 ht.pos.ne')).symm
  simp [reduced,level,ht]

lemma Interval.locally (hs : Interval B U ε) (i : ℕ) :
    LocallyLipschitzOn (Ioo 0 ε) (level B U i) := by
  have hf : LocallyLipschitzOn (Ioo 0 ε) (fun t => (t,reduced B U i t)) := by
    intro h hh
    obtain ⟨K,A,ha,hk⟩ := hs.lip i hh
    exact ⟨_,A,ha,LipschitzWith.id.lipschitzOnWith.prodMk hk⟩
  have hg : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1^2*z.2) := by fun_prop
  rw [funext (level_eq B U i)]
  exact hg.locallyLipschitz.comp_locallyLipschitzOn hf

lemma Interval.ae_derivative (hs : Interval B U ε) (i : ℕ) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), DifferentiableAt ℝ (reduced B U i) h :=
  (ae_restrict_iff' measurableSet_Ioo).mpr
    (LocallyLipschitzOn.ae_differentiableAt_of_mem (hs.lip i) isOpen_Ioo)

end Corner.Crossing
