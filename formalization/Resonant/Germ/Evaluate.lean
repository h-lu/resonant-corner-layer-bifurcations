module
public import Resonant.Germ.Translate

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} {x : E}

def slot (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] (k : ℕ) :
    Series →L[ℝ] 𝕜 :=
  (algebraMapCLM ℝ 𝕜).comp (BoundedContinuousFunction.evalCLM ℝ k)


variable {A : Type} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
def expansion (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A] (b : ℕ → A) :
    FormalMultilinearSeries 𝕜 𝕜 A :=
  fun k => ContinuousMultilinearMap.mkPiRing 𝕜 (Fin k) (b k)

omit [CompleteSpace 𝕜] in
lemma slot_norm (k : ℕ) : ‖slot 𝕜 k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖algebraMap ℝ 𝕜 (x k)‖ ≤ _
  rw [norm_algebraMap',one_mul]
  exact x.norm_coe_le_norm k

omit [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] in
lemma inside_series (b : ℕ → A) (hb : ∀ k, ‖b k‖ ≤ 1) (hz : ‖z‖ < 1) :
    z ∈ eball (0:𝕜) (expansion 𝕜 b).radius := by
  have he : (↑(1 : ℝ≥0) : ℝ≥0∞) ≤ (expansion 𝕜 b).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro k
    rw [expansion,ContinuousMultilinearMap.norm_mkPiRing,NNReal.coe_one,one_pow,mul_one]
    exact hb k
  exact mem_eball_zero_iff.mpr ((by simpa using inside hz : (‖z‖₊ : ℝ≥0∞) < ↑(1:ℝ≥0)).trans_le he)

def eval (ν : ℕ → ℕ) (a : Series) (z : 𝕜) : 𝕜 := (expansion (A := Series →L[ℝ] 𝕜) 𝕜 (fun k => slot 𝕜 (ν k))).sum z a

def atSeq (a : Series) : (Series →L[ℝ] 𝕜) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun L : Series →L[ℝ] 𝕜 => L a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖a‖ (fun L => (L.le_opNorm a).trans_eq (mul_comm ..))

lemma has (ν : ℕ → ℕ) (a : Series) (hz : ‖z‖ < 1) :
    HasSum (fun k => z^k * algebraMap ℝ 𝕜 (a (ν k))) (eval ν a z) := by
  have hh := ((expansion (A := Series →L[ℝ] 𝕜) 𝕜 (fun k => slot 𝕜 (ν k))).hasSum (inside_series (A := Series →L[ℝ] 𝕜) _ (fun k => slot_norm (ν k)) hz)).map (atSeq a) (atSeq a).continuous
  convert hh using 1
  ext k
  rw [Function.comp_apply,expansion,ContinuousMultilinearMap.mkPiRing_apply,Fin.prod_const]
  rfl
  rfl

omit [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] in
lemma postA {f : 𝕜 → A} (L : A →L[𝕜] 𝕜) (hf : AnalyticAt 𝕜 f z) :
    AnalyticAt 𝕜 (fun x => L (f x)) z := (L.analyticAt _).comp hf

lemma analytic (ν : ℕ → ℕ) (a : Series) (hz : ‖z‖ < 1) :
    AnalyticAt 𝕜 (eval ν a) z :=
  postA (A := Series →L[ℝ] 𝕜) (atSeq a) (FormalMultilinearSeries.analyticOnNhd z (inside_series (A := Series →L[ℝ] 𝕜) _ (fun k => slot_norm (ν k)) hz))

lemma joint (ν : ℕ → ℕ) {a : E → Series} {f : E → 𝕜}
    (ha : AnalyticAt ℝ a x) (hf : AnalyticAt ℝ f x) (hz : ‖f x‖ < 1) :
    AnalyticAt ℝ (fun y => eval ν (a y) (f y)) x := by
  have he : AnalyticAt ℝ (expansion (A := Series →L[ℝ] 𝕜) 𝕜 (fun k => slot 𝕜 (ν k))).sum (f x) :=
    (FormalMultilinearSeries.analyticOnNhd _ (inside_series (A := Series →L[ℝ] 𝕜) _ (fun k => slot_norm (ν k)) hz)).restrictScalars
  exact ((ContinuousLinearMap.id ℝ (Series →L[ℝ] 𝕜)).analyticAt_bilinear _).comp₂ (he.comp hf) ha

end Corner.Germ
