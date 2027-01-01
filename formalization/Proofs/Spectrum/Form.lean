module
public import Waves.Cells

/-! A closed graph realization of the energy space. Its three L² coordinates
are the value, the distributional derivative, and the weighted value.
The potential in the shifted quadratic form is 1 + A². -/
@[expose] public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

abbrev H := Lp ℝ 2 (volume : Measure ℝ)
abbrev Triple := WithLp 2 (H × WithLp 2 (H × H))
abbrev Weight := C(ℝ,ℝ)
abbrev Test := {φ : Line // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

def test (φ : Test) : H :=
  (φ.2.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) φ.2.2).toLp _
def testD (φ : Test) : H :=
  ((φ.2.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport (μ := volume) (p := 2)
    φ.2.2.deriv).toLp _
def testW (A : Weight) (φ : Test) : H :=
  ((A.continuous.mul φ.2.1.continuous).memLp_of_hasCompactSupport (μ := volume) (p := 2)
    φ.2.2.mul_left).toLp _

lemma test_ae (φ : Test) : ⇑(test φ) =ᵐ[volume] φ.1 := MemLp.coeFn_toLp _
lemma testD_ae (φ : Test) : ⇑(testD φ) =ᵐ[volume] deriv φ.1 := MemLp.coeFn_toLp _
lemma testW_ae (A : Weight) (φ : Test) :
    ⇑(testW A φ) =ᵐ[volume] fun t => A t * φ.1 t := MemLp.coeFn_toLp _

def valL : Triple →L[ℝ] H := WithLp.fstL 2 ℝ _ _
def gradL : Triple →L[ℝ] H := (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
def wtL : Triple →L[ℝ] H := (WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)

def derivTest (φ : Test) : Triple →L[ℝ] ℝ :=
  (innerSL ℝ (testD φ)).comp valL + (innerSL ℝ (test φ)).comp gradL
def weightTest (A : Weight) (φ : Test) : Triple →L[ℝ] ℝ :=
  (innerSL ℝ (testW A φ)).comp valL - (innerSL ℝ (test φ)).comp wtL

def graph (A : Weight) : Submodule ℝ Triple :=
  ⨅ φ : Test, ((derivTest φ).ker ⊓ (weightTest A φ).ker)

lemma mem_graph (A : Weight) (x : Triple) : x ∈ graph A ↔ ∀ φ : Test,
    ⟪testD φ, valL x⟫ = -⟪test φ, gradL x⟫ ∧
    ⟪testW A φ, valL x⟫ = ⟪test φ, wtL x⟫ := by
  simp only [graph,Submodule.mem_iInf,Submodule.mem_inf]
  apply forall_congr'; intro φ
  change (⟪testD φ,valL x⟫ + ⟪test φ,gradL x⟫ = 0 ∧
    ⟪testW A φ,valL x⟫ - ⟪test φ,wtL x⟫ = 0) ↔ _
  simp only [add_eq_zero_iff_eq_neg,sub_eq_zero]

lemma closed_graph (A : Weight) : IsClosed (graph A : Set Triple) := by
  rw [graph,Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (derivTest φ).isClosed_ker.inter (weightTest A φ).isClosed_ker

instance complete (A : Weight) : CompleteSpace (graph A) := (closed_graph A).completeSpace_coe

variable {A : Weight}

def J (A : Weight) : graph A →L[ℝ] H := valL.comp (graph A).subtypeL
def D (A : Weight) : graph A →L[ℝ] H := gradL.comp (graph A).subtypeL
def M (A : Weight) : graph A →L[ℝ] H := wtL.comp (graph A).subtypeL

lemma J_le (u : graph A) : ‖J A u‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.val
lemma D_le (u : graph A) : ‖D A u‖ ≤ ‖u‖ :=
  (WithLp.norm_fst_le _ u.val.snd).trans (WithLp.norm_snd_le _ u.val)
lemma M_le (u : graph A) : ‖M A u‖ ≤ ‖u‖ :=
  (WithLp.norm_snd_le _ u.val.snd).trans (WithLp.norm_snd_le _ u.val)

lemma graph_inner (u v : graph A) :
    ⟪u,v⟫ = ⟪J A u,J A v⟫ + (⟪D A u,D A v⟫ + ⟪M A u,M A v⟫) := by
  change ⟪u.val,v.val⟫ = _
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]; rfl

lemma integral_inner (u v : H) : ⟪u,v⟫ = ∫ t, u t * v t := by
  simp only [L2.inner_def,Real.inner_apply]

lemma inner_ae {u v : H} {f g : Line} (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) :
    ⟪u,v⟫ = ∫ t, f t * g t := by
  rw [integral_inner]
  exact integral_congr_ae (hu.mul hv)

lemma loc (u : H) : LocallyIntegrable (⇑u) volume := (Lp.memLp _).locallyIntegrable (by norm_num)

lemma weight_ae (u : graph A) : ⇑(M A u) =ᵐ[volume] fun t => A t * J A u t := by
  apply ae_eq_of_integral_contDiff_smul_eq (loc _) ((loc _).continuous_mul A.continuous)
  intro f hf hc
  let φ : Test := ⟨f,hf,hc⟩
  have h : ⟪testW A φ,J A u⟫ = ⟪test φ,M A u⟫ := ((mem_graph A _).mp u.property φ).2
  rw [inner_ae (testW_ae _ _) EventuallyEq.rfl,inner_ae (test_ae _) EventuallyEq.rfl] at h
  simp only [smul_eq_mul]
  refine h.symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by dsimp [φ]; ring)

end Tangential.LineForm

