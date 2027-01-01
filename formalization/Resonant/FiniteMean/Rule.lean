module
public import Resonant.FiniteMean.Criteria
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {P : Controls → Field N} {Q : Request N} {Ψ₀ : ℕ → Field N} {I : ℕ → ℕ}

lemma eventual_success (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Baseline v d D U) (hh : Down H) (hq : Feasible d U J Q)
    (hp : Admissible d P) (i : ℕ) :
    ∀ᶠ m in atTop, Success v d D U H J Q i P m := by
  obtain ⟨hp,a,ha,b,hb,ho⟩ := hp
  obtain ⟨B⟩ := hu.coefficients hd ha hb
  obtain ⟨W,hw,he⟩ := full_reference hv hd hl hp
  obtain ⟨χ,hχ⟩ := cut_exists one_pos
  let n := 3*(J+i)
  have ht := trial_small B hu hd (ann_interior hd hb a) hp ho i n
  have hs := radius hd (B.control hp n) i
  have hz : Tendsto (fun m => Real.sqrt (2*H m)) atTop (𝓝 0) := by
    simpa using (hh.2.2.const_mul 2).sqrt
  filter_upwards [hq i P hp a ha b hb ho B,(center_limit hh).eventually ht,
    (center_limit hh).eventually hs,hz.eventually (gt_mem_nhds ha)] with m h₁ h₂ h₃ h₄
  refine ⟨fun u => extend χ (H m) (W u) (B.trial P n u),B.iter (held P) n,?_,h₁⟩
  refine ⟨⟨fun u => ref_extend hχ (hw u) _ _,fun u w h => ?_⟩,
    h₂.congr (fun u h hh' => (extend_eq hχ (hh.1 m) hh'.1 _ _).symm),h₃,
    fun u h hh' => extend_eq hχ (hh.1 m) hh'.1 _ _,a,h₄,b,hb,B.supported ho n⟩
  simp only [he _ _ h,trial_eq B h]

def fill (s : Fin i → ℕ) (j : ℕ) := if h : j < i then s ⟨j,h⟩ else 0

lemma fill_eq (A : Frame d D ρ) (H : ℕ → ℝ) (J : ℕ) (L : ℝ)
    (χ₁ χ₂ : Line) (Ψ₀ : ℕ → Field N) (I : ℕ → ℕ) (i : ℕ) :
    prefixMap (familyAt A H J L χ₁ χ₂ Ψ₀ (fill (history I i))) i =
    prefixMap (familyAt A H J L χ₁ χ₂ Ψ₀ I) i := by
  funext u
  unfold prefixMap prior
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : fill (history I i) j = I j := by simp [fill,history,Finset.mem_range.mp hj]
  funext x
  simp only [Pulses.term,Pulses.S,Pulses.nu,Pulses.D₀,familyAt,pulses,Function.comp_apply,he]

def rule (v : Normal) (U : Family N) (A : Frame d D ρ) (H : ℕ → ℝ)
    (J : ℕ) (L : ℝ) (χ₁ χ₂ : Line) (Ψ₀ : ℕ → Field N) (Q : Request N) : Condition :=
  fun i s m =>
    let P := prefixMap (familyAt A H J L χ₁ χ₂ Ψ₀ (fill s)) i
    Admissible d P → Success v d D U H J Q i P m

lemma late_rule (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Baseline v d D U) (hh : Down H) (hq : Feasible d U J Q)
    (A : Frame d D ρ) (L : ℝ) (χ₁ χ₂ : Line) (Ψ₀ : ℕ → Field N) :
    Late (rule v U A H J L χ₁ χ₂ Ψ₀ Q) := by
  intro i s
  by_cases hp : Admissible d (prefixMap (familyAt A H J L χ₁ χ₂ Ψ₀ (fill s)) i)
  · exact (eventual_success hv hd hl hu hh hq hp i).mono fun _ hi _ => hi
  exact Eventually.of_forall fun _ h => (hp h).elim


end Corner.FiniteMean
