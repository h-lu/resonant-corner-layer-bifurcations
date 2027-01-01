module
public import Resonant.Packets.Mirror

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}
variable {P : System v M h} {ξ η ζ : Coeff S r}
variable {y y₁ : H} {u₂ v₂ w₂ : graph S.A}

def reflect (S : Scale) (u : graph S.A) := encode S (conjJet (jet u))

lemma reflect_rep (hu : Represents u₂ U) : Represents (reflect S u₂) (conjJet U) := by
  have he : encode S (conjJet U) = reflect S u₂ := by
    refine encoded_unique (conj_domain (hu.domain S)) (conj_domain ((realizes u₂).domain S)) S ?_
    exact EventuallyEq.star (hu.val.symm : Function.uncurry U.val =ᵐ[meridianMeasure] _)
  exact he ▸ encoded S (conj_domain (hu.domain S))

lemma reflect_rapid (S : Scale) (hf : rapidWave f) :
    reflect S (Meridian.lift S hf) = Meridian.lift S (star_rapid hf) :=
  lift_ext _ (reflect_rep (lifted _ _)).val

lemma reflect_zero (S : Scale) : reflect S 0 = 0 := by
  have h := (reflect_rep (S := S) (Represents.zero S.A)).val
  change Rep _ (star (0:Wave)) at h
  rw [star_zero] at h
  exact J_injective S.L S.A (h.eq (Represents.zero S.A).val)

lemma reflect_twice (u : graph S.A) : reflect S (reflect S u) = u := by
  have hv := (reflect_rep (reflect_rep (realizes u))).val
  change Rep _ (star (star (jet u).val)) at hv
  rw [star_star] at hv
  exact J_injective S.L _ (hv.eq (realizes u).val)

lemma reflect_add (u v : graph S.A) :
    reflect S (u+v) = reflect S u + reflect S v := by
  apply J_injective S.L S.A
  rw [map_add]
  have h := (reflect_rep (S := S) (realizes (u+v))).val
  refine h.eq (Rep.congr ((reflect_rep (S := S) (realizes u)).val.add
    (reflect_rep (S := S) (realizes v)).val) ?_)
  have ha := ((realizes u).val.add (realizes v).val)
  rw [← map_add] at ha
  have he := ha.unique (realizes (u+v)).val
  change WaveEqual (star (jet u).val + star (jet v).val) _
  rw [← star_add]
  exact EventuallyEq.star he

lemma reflect_sub (u v : graph S.A) :
    reflect S (u-v) = reflect S u - reflect S v := by
  rw [eq_sub_iff_add_eq,← reflect_add,sub_add_cancel]

lemma conjugate_norm (hy : Rep y f) (hz : Rep y₁ (star f)) : ‖y₁‖^2 = ‖y‖^2 := by
  rw [hy.norm_sq,hz.norm_sq,waveNorm_star]

lemma reflect_norm (u : graph S.A) : ‖reflect S u‖ = ‖u‖ := by
  let V := jet u
  have hv := realizes u
  have hw := reflect_rep (S := S) hv
  have he : times S.A (conjJet (jet u)).val = star (times S.A (jet u).val) := by
    funext z x
    simp only [times,conjJet,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_ofReal]
  have hb := hw.weight
  rw [he] at hb
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),graph_norm,graph_norm,
    conjugate_norm hv.val hw.val,conjugate_norm hv.z hw.z,conjugate_norm hv.x hw.x,
    conjugate_norm hv.weight hb]

lemma code_mirror (S : Scale) (hY : realDomain M Y) (i : Fin r) (m : ℤ) :
    code S Y i (-m) = reflect S (code S Y i m) :=
  jet_ext (coded S hY i (-m)) (reflect_rep (coded S hY i m)) ((hY i).1 m).2.1 S.L

lemma code_plane (S : Scale) (hY : realDomain M Y) (hp : (M i).toroidal = false)
    (hm : m ≠ 0) : code S Y i m = 0 :=
  jet_ext (coded S hY i m) (Represents.zero S.A) (((hY i).1 m).2.2 hp hm) S.L


end Corner.Packets
