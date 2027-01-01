module
public import Resonant.Surface.Graph

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

structure Sheet (N : ℕ) where
  d : Data N
  D : Set (E N)
  hd : Geometry d
  label : Label d D

namespace Sheet
variable (B : Sheet N)
lemma compact : IsCompact B.D := Locality.label_compact B.hd B.label
lemma measurable : MeasurableSet B.D := B.compact.measurableSet
lemma finite : IsFiniteMeasure ((area N).restrict B.D) := Tube.finite B.hd B.label.1

def core : Submodule ℝ (Jet B.D) where
  carrier := {u | ∃ f, Rep B.d u f}
  zero_mem' := ⟨0,Rep.zero ..⟩
  add_mem' := by
    rintro _ _ ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,hf.add B.measurable hg⟩
  smul_mem' := by
    rintro c _ ⟨f,hf⟩
    exact ⟨c • f,hf.smul B.measurable c⟩

abbrev space := B.core.topologicalClosure
abbrev L2 := H B.D

def J : B.space →L[ℝ] B.L2 := (value B.D).comp B.space.subtypeL
def G : B.space →L[ℝ] Vectors B.D := (vector B.D).comp B.space.subtypeL

def Reads (u : B.space) (f : Field N) := Rep B.d u.val f

lemma read (hf : C2 B.D f) : ∃ u, B.Reads u f := by
  obtain ⟨v,hv⟩ := represent B.hd B.label hf
  exact ⟨⟨v,B.core.le_topologicalClosure ⟨_,hv⟩⟩,hv⟩

lemma norm_sq (u : B.space) : ‖u‖^2 = ‖B.J u‖^2 + ‖B.G u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

lemma dense : Dense {u : B.space | ∃ f, B.Reads u f} := by
  intro u
  obtain ⟨z,hz,h⟩ := mem_closure_iff_seq_limit.mp
    (show u.val ∈ closure (B.core : Set (Jet B.D)) from u.property)
  let y (i : ℕ) : B.space := ⟨z i,B.core.le_topologicalClosure (hz i)⟩
  exact mem_closure_of_tendsto (show Tendsto y atTop (𝓝 u) from
    tendsto_subtype_rng.mpr h) (Eventually.of_forall fun i => hz i)

lemma approx (u : B.space) :
    ∃ z : ℕ → B.space, (∀ i, ∃ f, B.Reads (z i) f) ∧ Tendsto z atTop (𝓝 u) :=
  mem_closure_iff_seq_limit.mp (B.dense u)

lemma dense_J : DenseRange B.J := by
  have := B.finite
  let R := LinearMap.range B.J.toLinearMap
  have he : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 0
    apply Lp.ext
    have hi : Integrable g ((area N).restrict B.D) := (Lp.memLp g).integrable (by norm_num)
    refine EventuallyEq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable ?_)
      (Lp.coeFn_zero ..).symm
    intro f hf _
    obtain ⟨u,hu⟩ := B.read (f := f) fun _ _ => (hf.of_le (by simp)).contDiffAt
    have hh := (R.mem_orthogonal g).mp hg (B.J u) ⟨u,rfl⟩
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [show ⇑(B.J u) =ᵐ[(area N).restrict B.D] f from hu.2.1] with y hy
    simp [hy,mul_comm]
  have ht : R.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]
  change Dense (R : Set B.L2)
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ht,Submodule.top_coe]

end Sheet

end Corner.Surface
