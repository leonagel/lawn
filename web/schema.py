"""The JSON schema for a formalized theory (Claude's structured output)."""

_STR = {"type": "string"}

THEORY_SCHEMA: dict = {
    "type": "object",
    "additionalProperties": False,
    "required": ["title", "summary", "authorities", "rules", "premises",
                 "priorities", "queries", "notes"],
    "properties": {
        "title": _STR,
        "summary": _STR,
        "authorities": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["id", "cite", "level", "jurisdiction", "enacted"],
                "properties": {
                    "id": _STR,
                    "cite": _STR,
                    "level": {"type": "string", "enum": [
                        "constitution", "statute", "regulation", "bindingPrecedent",
                        "persuasivePrecedent", "secondary"]},
                    "jurisdiction": _STR,
                    "enacted": {"type": "integer"},
                },
            },
        },
        "rules": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["id", "name", "authority", "antecedents", "conclusion",
                             "exception_of", "exception_args"],
                "properties": {
                    "id": _STR,
                    "name": _STR,
                    "authority": _STR,
                    "antecedents": {"type": "array", "items": _STR},
                    "conclusion": _STR,
                    "exception_of": _STR,
                    "exception_args": {"type": "array", "items": _STR},
                },
            },
        },
        "premises": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["id", "claim", "kind", "burden", "standard", "authority", "note"],
                "properties": {
                    "id": _STR,
                    "claim": _STR,
                    "kind": {"type": "string", "enum": [
                        "stipulated", "found", "alleged", "assumption", "interpretation"]},
                    "burden": {"type": "string", "enum": [
                        "plaintiff", "defendant", "prosecution", "nobody"]},
                    "standard": {"type": "string", "enum": [
                        "preponderance", "clearAndConvincing", "beyondReasonableDoubt"]},
                    "authority": _STR,
                    "note": _STR,
                },
            },
        },
        "priorities": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["winner", "loser"],
                "properties": {"winner": _STR, "loser": _STR},
            },
        },
        "queries": {
            "type": "array",
            "items": {
                "type": "object",
                "additionalProperties": False,
                "required": ["claim", "expect", "question"],
                "properties": {
                    "claim": _STR,
                    "expect": {"type": "string", "enum": ["accepted", "open", "rejected", "none"]},
                    "question": _STR,
                },
            },
        },
        "notes": {"type": "array", "items": _STR},
    },
}
