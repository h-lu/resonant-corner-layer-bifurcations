module
public import Resonant.FiniteMean.Window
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

variable {P : Controls → Field N}

lemma iteration_eq (B : Coefficients d U K) (he : P u = P w) (n : ℕ) :
    B.iter (held P) n u = B.iter (held P) n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext h x
    simp only [Coefficients.iter,Coefficients.step,lap,cubeH,lift,Pi.mul_apply,
      Pi.add_apply,Pi.sub_apply,held,fixed] at *
    rw [ih,he]

lemma trial_eq (B : Coefficients d U K) (he : P u = P w) (n : ℕ) :
    B.trial P n u = B.trial P n w := by
  have he' : held P u = held P w := congrArg fixed he
  simp only [Coefficients.trial,Pi.add_apply,lift,he',iteration_eq B he n]

def Chosen (v : Normal) (d : Data N) (D : Set (E N)) (P : Controls → Field N)
    (F : Controls → Family N) :=
  (∀ u, Reference v (input d P u) D (F u)) ∧ ∀ u w, P u = P w → F u = F w

def AtScale (v : Normal) (d : Data N) (D : Set (E N)) (P : Controls → Field N)
    (i n : ℕ) (r : ℝ) :=
  ∃ F, Chosen v d D P F ∧ ErrorAt d P F i n r

lemma full_reference (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hp : Bound d.closed 0 (held P)) :
    ∃ F, Chosen v d D P F := by
  obtain ⟨h,hh⟩ := hp.nice.exists
  have H (p : Field N) (hs : Smooth d.closed p) :
      ∃ U, Reference v (d.mean (d.p+p)) D U :=
    single_reference hv (Means.mean_geometry hd (fun _ hx =>
      (hd.mean_smooth _ hx).add (hs _ hx))) hl
  choose! T hT using H
  exact ⟨fun u => T (P u),fun u => hT _ (fun x hx => at_x (hh _ hx u)),
    fun u w he => congrArg T he⟩

lemma stage (B : Coefficients d U K) (hu : Baseline v d D U) (hv : Calibrated v)
    (hd : Geometry d) (hl : Label d D) (hk : K ⊆ d.Ω)
    (hp : Bound d.closed 0 (held P)) (ho : OnRing K (held P)) (i n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AtScale v d D P i n r := by
  obtain ⟨W,hw,he⟩ := full_reference hv hd hl hp
  obtain ⟨χ,hχ⟩ := cut_exists one_pos
  filter_upwards [trial_small B hu hd hk hp ho i n,RefBuild.small] with r hr hpos
  refine ⟨fun u => extend χ r (W u) (B.trial P n u),⟨fun u => ref_extend hχ (hw u) r _,
    fun u w ht => ?_⟩,hr.congr (fun u h hh => (extend_eq hχ hpos.1 hh.1 _ _).symm)⟩
  simp only [he _ _ ht,trial_eq B ht]

theorem finite_stage (hu : Baseline v d D U) (hv : Calibrated v)
    (hd : Geometry d) (hl : Label d D) (ha : 0 < a) (hb : b < d.r₀)
    (hp : Bound d.closed 0 (held P)) (ho : OnRing (ann d a b) (held P)) (i n : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AtScale v d D P i n r := by
  obtain ⟨B⟩ := hu.coefficients hd ha hb
  exact stage B hu hv hd hl (ann_interior hd hb a) hp ho i n


end Corner.FiniteMean
