module
public import Resonant.PulseBase.Patch

@[expose] public noncomputable section
namespace Corner.PulseBase
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside Physical RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {T : Collar d} {L : Layout d} {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}

def shared (T : Collar d) (D E' : Set (E N)) :=
  {z ∈ chart T | T.π z.1 ∈ D ↔ T.π z.1 ∈ E'}

lemma shared_open (hd : Geometry d) (hD : Label d D) (hE : Label d E') (T : Collar d) :
    IsOpen (shared T D E') := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,r⟩ ⟨hx,he⟩
  have hg (D : Set (E N)) (h : Label d D) :
      ∀ᶠ w : E N × ℝ in 𝓝 (x,r), T.π w.1 ∈ D ↔ T.π x ∈ D := by
    have hs := projected_split hd h T
    by_cases ht : T.π x ∈ D
    · exact (continuousAt_fst.eventually (hs.yes.eventually_mem ⟨hx.1,ht⟩)).mono
        fun _ hi => iff_of_true hi.2 ht
    exact (continuousAt_fst.eventually (hs.no.eventually_mem ⟨hx.1,ht⟩)).mono
      fun _ hi => iff_of_false hi.2 ht
  filter_upwards [(chart_open T).eventually_mem hx,hg _ hD,hg _ hE] with w hw h₁ h₂
  exact ⟨hw,h₁.trans (he.trans h₂.symm)⟩

lemma shared_star (T : Collar d) (D E' : Set (E N)) : radialStar (shared T D E') :=
  fun _ hx => ⟨chart_star T ⟨hx.1.1,hx.2⟩,hx.1.2⟩

lemma peel_eqOn {B : Set (E N × ℝ)} {P Q : E N × ℝ → Line} (ho : IsOpen B)
    (hs : radialStar B) (he : EqOn P Q B) : EqOn (peel P) (peel Q) B := by
  intro z hz
  funext s
  unfold peel avg
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hp : compress (z,a.val) ∈ B := hs ⟨hz,a.2⟩
  have he' := he.eventuallyEq_of_mem (ho.mem_nhds hp)
  have eq : (fun y => P y s) =ᶠ[𝓝 (compress (z,a.val))] fun y => Q y s :=
    he'.mono fun _ h => congrFun h s
  have hh := eq.fderiv_eq (𝕜 := ℝ)
  exact congrArg ((1:ℝ) • ·) (DFunLike.congr_fun hh (0,1))

def profile (T : Collar d) (A B : Coeff N) (D : Set (E N)) :=
  patch (T.π ⁻¹' D) A B

lemma via_eqOn {i : ℕ} (T : Collar d) (A B : Coeff N) :
    EqOn (via T (profile T A B D i)) (via T (profile T A B E' i)) (shared T D E') := by
  rintro ⟨x,r⟩ ⟨hx,he⟩
  have ht : T.π (T.X (x,r)) = T.π x := (T.inverse _ (foot_mem hx.1) _ hx.2).2
  change T.π x ∈ D ↔ T.π x ∈ E' at he
  simp only [via,Function.comp_apply,profile,patch,NormalODE.blend,mem_preimage,ht,he]

lemma central_eq (hd : Geometry d) (hD : Label d D) (hE : Label d E')
    (T : Collar d) (A B : Coeff N) (hy : y ∈ d.surface) (he : y ∈ D ↔ y ∈ E') (i : ℕ) :
    central T (profile T A B D) i y = central T (profile T A B E') i y := by
  have hm : EqOn (moving T (profile T A B D) i) (moving T (profile T A B E') i)
      (shared T D E') := by
    induction i with
    | zero => exact via_eqOn T A B
    | succ i ih =>
      have h := peel_eqOn (shared_open hd hD hE T) (shared_star T _ _) ih
      intro z hz
      rw [moving,moving,Pi.add_apply,Pi.add_apply,via_eqOn T A B hz,Pi.mul_apply,Pi.mul_apply,h hz]
  exact hm ⟨chart_point hd T hy,by simpa only [(T.base hd hy).2] using he⟩


end Corner.PulseBase
